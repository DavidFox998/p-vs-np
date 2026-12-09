/-!
# The Tapestry — Tanakh 31-Ruth, part 1 of 1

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


/-- Ruth 1:1 (Pym 75, 4222). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Pe, .Tet],
    [.He, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Bet, .Shin, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 75 ∧ verseTotal .Hebrew v0_0 = 4222 := ⟨rfl, rfl⟩

/-- Ruth 1:2 (Pym 82, 5102). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Tav, .Vav],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Mem, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav, .NunFinal],
    [.Alef, .Pe, .Resh, .Tav, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Shin, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 82 ∧ verseTotal .Hebrew v0_1 = 5102 := ⟨rfl, rfl⟩

/-- Ruth 1:3 (Pym 33, 2424). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Tav, .Shin, .Alef, .Resh],
    [.He, .Yod, .Alef],
    [.Vav, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 33 ∧ verseTotal .Hebrew v0_2 = 2424 := ⟨rfl, rfl⟩

/-- Ruth 1:4 (Pym 54, 5737). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Bet, .Yod, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Tav],
    [.Ayin, .Resh, .Pe, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Resh, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 54 ∧ verseTotal .Hebrew v0_3 = 5737 := ⟨rfl, rfl⟩

/-- Ruth 1:5 (Pym 48, 3211). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Vav, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Shin, .Alef, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Mem, .Shin, .Nun, .Yod],
    [.Yod, .Lamed, .Dalet, .Yod, .He],
    [.Vav, .Mem, .Alef, .Yod, .Shin, .He]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 48 ∧ verseTotal .Hebrew v0_4 = 3211 := ⟨rfl, rfl⟩

/-- Ruth 1:6 (Pym 62, 4689). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed, .Tav, .Yod, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 62 ∧ verseTotal .Hebrew v0_5 = 4689 := ⟨rfl, rfl⟩

/-- Ruth 1:7 (Pym 57, 4767). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Tav, .Yod],
    [.Kaf, .Lamed, .Tav, .Yod, .He],
    [.Ayin, .Mem, .He],
    [.Vav, .Tav, .Lamed, .Kaf, .Nun, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 57 ∧ verseTotal .Hebrew v0_6 = 4767 := ⟨rfl, rfl⟩

/-- Ruth 1:8 (Pym 72, 6007). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Kaf, .Lamed, .Tav, .Yod, .He],
    [.Lamed, .Kaf, .Nun, .He],
    [.Shin, .Bet, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 72 ∧ verseTotal .Hebrew v0_7 = 6007 := ⟨rfl, rfl⟩

/-- Ruth 1:9 (Pym 54, 4238). -/
def v0_8 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Nun, .Vav, .Het, .He],
    [.Alef, .Shin, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Shin, .Qof],
    [.Lamed, .He, .NunFinal],
    [.Vav, .Tav, .Shin, .Alef, .Nun, .He],
    [.Qof, .Vav, .Lamed, .NunFinal],
    [.Vav, .Tav, .Bet, .Kaf, .Yod, .Nun, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 54 ∧ verseTotal .Hebrew v0_8 = 4238 := ⟨rfl, rfl⟩

/-- Ruth 1:10 (Pym 22, 1706). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.Lamed, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Nun, .Shin, .Vav, .Bet],
    [.Lamed, .Ayin, .Mem, .KafFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 22 ∧ verseTotal .Hebrew v0_9 = 1706 := ⟨rfl, rfl⟩

/-- Ruth 1:11 (Pym 55, 3233). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Shin, .Bet, .Nun, .He],
    [.Bet, .Nun, .Tav, .Yod],
    [.Lamed, .Mem, .He],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Ayin, .Mem, .Yod],
    [.He, .Ayin, .Vav, .Dalet],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Yod],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 55 ∧ verseTotal .Hebrew v0_10 = 3233 := ⟨rfl, rfl⟩

/-- Ruth 1:12 (Pym 70, 5364). -/
def v0_11 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Nun, .He],
    [.Bet, .Nun, .Tav, .Yod],
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Zayin, .Qof, .Nun, .Tav, .Yod],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Tav, .Qof, .Vav, .He],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 70 ∧ verseTotal .Hebrew v0_11 = 5364 := ⟨rfl, rfl⟩

/-- Ruth 1:13 (Pym 74, 4663). -/
def v0_12 : VerseOf .Hebrew := [
    [.He, .Lamed, .He, .NunFinal],
    [.Tav, .Shin, .Bet, .Resh, .Nun, .He],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Dalet, .Lamed, .Vav],
    [.He, .Lamed, .He, .NunFinal],
    [.Tav, .Ayin, .Gimel, .Nun, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef, .He],
    [.Bet, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 74 ∧ verseTotal .Hebrew v0_12 = 4663 := ⟨rfl, rfl⟩

/-- Ruth 1:14 (Pym 43, 3900). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Nun, .He],
    [.Qof, .Vav, .Lamed, .NunFinal],
    [.Vav, .Tav, .Bet, .Kaf, .Yod, .Nun, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Shin, .Qof],
    [.Ayin, .Resh, .Pe, .He],
    [.Lamed, .Het, .Mem, .Vav, .Tav, .He],
    [.Vav, .Resh, .Vav, .Tav],
    [.Dalet, .Bet, .Qof, .He],
    [.Bet, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 43 ∧ verseTotal .Hebrew v0_13 = 3900 := ⟨rfl, rfl⟩

/-- Ruth 1:15 (Pym 42, 2729). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Shin, .Bet, .He],
    [.Yod, .Bet, .Mem, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .He],
    [.Shin, .Vav, .Bet, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Bet, .Mem, .Tav, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 42 ∧ verseTotal .Hebrew v0_14 = 2729 := ⟨rfl, rfl⟩

/-- Ruth 1:16 (Pym 76, 5146). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Gimel, .Ayin, .Yod],
    [.Bet, .Yod],
    [.Lamed, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Yod, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 76 ∧ verseTotal .Hebrew v0_15 = 5146 := ⟨rfl, rfl⟩

/-- Ruth 1:17 (Pym 59, 4067). -/
def v0_16 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Qof, .Bet, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Vav, .Kaf, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Vav, .Tav],
    [.Yod, .Pe, .Resh, .Yod, .Dalet],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 59 ∧ verseTotal .Hebrew v0_16 = 4067 := ⟨rfl, rfl⟩

/-- Ruth 1:18 (Pym 35, 3240). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Tav, .Alef, .Mem, .Tsadi, .Tav],
    [.He, .Yod, .Alef],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Tav, .Het, .Dalet, .Lamed],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 35 ∧ verseTotal .Hebrew v0_17 = 3240 := ⟨rfl, rfl⟩

/-- Ruth 1:19 (Pym 68, 4723). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Kaf, .Nun, .He],
    [.Shin, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Alef, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Tav, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Nun, .Ayin, .Mem, .Yod]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 68 ∧ verseTotal .Hebrew v0_18 = 4723 := ⟨rfl, rfl⟩

/-- Ruth 1:20 (Pym 46, 3046). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Lamed, .Yod],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Qof, .Resh, .Alef, .NunFinal],
    [.Lamed, .Yod],
    [.Mem, .Resh, .Alef],
    [.Kaf, .Yod],
    [.He, .Mem, .Resh],
    [.Shin, .Dalet, .Yod],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 46 ∧ verseTotal .Hebrew v0_19 = 3046 := ⟨rfl, rfl⟩

/-- Ruth 1:21 (Pym 61, 3206). -/
def v0_20 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Lamed, .Kaf, .Tav, .Yod],
    [.Vav, .Resh, .Yod, .Qof, .MemFinal],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Lamed, .Yod],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Ayin, .Nun, .He],
    [.Bet, .Yod],
    [.Vav, .Shin, .Dalet, .Yod],
    [.He, .Resh, .Ayin],
    [.Lamed, .Yod]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 61 ∧ verseTotal .Hebrew v0_20 = 3206 := ⟨rfl, rfl⟩

/-- Ruth 1:22 (Pym 65, 5259). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Resh, .Vav, .Tav],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod, .He],
    [.Kaf, .Lamed, .Tav, .He],
    [.Ayin, .Mem, .He],
    [.He, .Shin, .Bet, .He],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Tav, .Het, .Lamed, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 65 ∧ verseTotal .Hebrew v0_21 = 5259 := ⟨rfl, rfl⟩

/-- Ruth 2:1 (Pym 44, 2676). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Nun, .Ayin, .Mem, .Yod],
    [.Mem, .Yod, .Dalet, .Ayin],
    [.Lamed, .Alef, .Yod, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Bet, .Ayin, .Zayin]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 44 ∧ verseTotal .Hebrew v0_22 = 2676 := ⟨rfl, rfl⟩

/-- Ruth 2:2 (Pym 74, 4681). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Vav, .Tav],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod, .He],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Alef, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Alef, .Lamed, .Qof, .Tet, .He],
    [.Bet, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Lamed, .Kaf, .Yod],
    [.Bet, .Tav, .Yod]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 74 ∧ verseTotal .Hebrew v0_23 = 4681 := ⟨rfl, rfl⟩

/-- Ruth 2:3 (Pym 63, 5513). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Vav, .Tav, .Lamed, .Qof, .Tet],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Qof, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh],
    [.Mem, .Qof, .Resh, .He],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Bet, .Ayin, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav],
    [.Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 63 ∧ verseTotal .Hebrew v0_24 = 5513 := ⟨rfl, rfl⟩

/-- Ruth 2:4 (Pym 53, 2184). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Bet, .Ayin, .Zayin],
    [.Bet, .Alef],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Qof, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 53 ∧ verseTotal .Hebrew v0_25 = 2184 := ⟨rfl, rfl⟩

/-- Ruth 2:5 (Pym 38, 2213). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Zayin],
    [.Lamed, .Nun, .Ayin, .Resh, .Vav],
    [.He, .Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.He, .Qof, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 38 ∧ verseTotal .Hebrew v0_26 = 2213 := ⟨rfl, rfl⟩

/-- Ruth 2:6 (Pym 57, 2811). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.He, .Qof, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Resh, .He],
    [.Mem, .Vav, .Alef, .Bet, .Yod, .He],
    [.He, .Yod, .Alef],
    [.He, .Shin, .Bet, .He],
    [.Ayin, .MemFinal],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Mem, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 57 ∧ verseTotal .Hebrew v0_27 = 2811 := ⟨rfl, rfl⟩

/-- Ruth 2:7 (Pym 72, 5538). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Qof, .Tet, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Yod],
    [.Bet, .Ayin, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Qof, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Vav, .Tav, .Ayin, .Mem, .Vav, .Dalet],
    [.Mem, .Alef, .Zayin],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .He],
    [.Zayin, .He],
    [.Shin, .Bet, .Tav, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Ayin, .Tet]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 72 ∧ verseTotal .Hebrew v0_28 = 5538 := ⟨rfl, rfl⟩

/-- Ruth 2:8 (Pym 71, 5674). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Zayin],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Yod],
    [.Lamed, .Lamed, .Qof, .Tet],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Het, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Vav, .Resh, .Yod],
    [.Mem, .Zayin, .He],
    [.Vav, .Kaf, .He],
    [.Tav, .Dalet, .Bet, .Qof, .Yod, .NunFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Ayin, .Resh, .Tav, .Yod]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 71 ∧ verseTotal .Hebrew v0_29 = 5674 := ⟨rfl, rfl⟩

/-- Ruth 2:9 (Pym 92, 7646). -/
def v0_30 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Nun, .Gimel, .Ayin, .KafFinal],
    [.Vav, .Tsadi, .Mem, .Tav],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .Tav],
    [.Mem, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Bet, .Vav, .NunFinal],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 92 ∧ verseTotal .Hebrew v0_30 = 7646 := ⟨rfl, rfl⟩

/-- Ruth 2:10 (Pym 63, 4449). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .He, .Kaf, .Yod, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 63 ∧ verseTotal .Hebrew v0_31 = 4449 := ⟨rfl, rfl⟩

/-- Ruth 2:11 (Pym 100, 7940). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Ayin, .Zayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Gimel, .Dalet],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Het, .Mem, .Vav, .Tav, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Yod, .Shin, .KafFinal],
    [.Vav, .Tav, .Ayin, .Zayin, .Bet, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .KafFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Vav, .Tav, .Lamed, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 100 ∧ verseTotal .Hebrew v0_32 = 7940 := ⟨rfl, rfl⟩

/-- Ruth 2:12 (Pym 61, 5527). -/
def v0_33 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Ayin, .Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Mem, .Shin, .Kaf, .Resh, .Tav, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav],
    [.Lamed, .Het, .Samekh, .Vav, .Tav],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .Vav]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 61 ∧ verseTotal .Hebrew v0_33 = 5527 := ⟨rfl, rfl⟩

/-- Ruth 2:13 (Pym 66, 4620). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Het, .Mem, .Tav, .Nun, .Yod],
    [.Vav, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .He, .Yod, .He],
    [.Kaf, .Alef, .Het, .Tav],
    [.Shin, .Pe, .Het, .Tav, .Yod, .KafFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 66 ∧ verseTotal .Hebrew v0_34 = 4620 := ⟨rfl, rfl⟩

/-- Ruth 2:14 (Pym 84, 6858). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Bet, .Ayin, .Zayin],
    [.Lamed, .Ayin, .Tav],
    [.He, .Alef, .Kaf, .Lamed],
    [.Gimel, .Shin, .Yod],
    [.He, .Lamed, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Het, .MemFinal],
    [.Vav, .Tet, .Bet, .Lamed, .Tav],
    [.Pe, .Tav, .KafFinal],
    [.Bet, .Het, .Mem, .TsadiFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Mem, .Tsadi, .Dalet],
    [.He, .Qof, .Vav, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Bet, .Tet],
    [.Lamed, .He],
    [.Qof, .Lamed, .Yod],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Tav, .Shin, .Bet, .Ayin],
    [.Vav, .Tav, .Tav, .Resh]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 84 ∧ verseTotal .Hebrew v0_35 = 6858 := ⟨rfl, rfl⟩

/-- Ruth 2:15 (Pym 51, 3471). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Lamed, .Lamed, .Qof, .Tet],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Bet, .Ayin, .Zayin],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Mem, .Resh, .Yod, .MemFinal],
    [.Tav, .Lamed, .Qof, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Lamed, .Yod, .Mem, .Vav, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 51 ∧ verseTotal .Hebrew v0_36 = 3471 := ⟨rfl, rfl⟩

/-- Ruth 2:16 (Pym 40, 3185). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Lamed],
    [.Tav, .Shin, .Lamed, .Vav],
    [.Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Tsadi, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Zayin, .Bet, .Tav, .MemFinal],
    [.Vav, .Lamed, .Qof, .Tet, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Ayin, .Resh, .Vav],
    [.Bet, .He]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 40 ∧ verseTotal .Hebrew v0_37 = 3185 := ⟨rfl, rfl⟩

/-- Ruth 2:17 (Pym 43, 3445). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Qof, .Tet],
    [.Bet, .Shin, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Tav, .Het, .Bet, .Tet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Tet, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Yod, .Pe, .He],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 43 ∧ verseTotal .Hebrew v0_38 = 3445 := ⟨rfl, rfl⟩

/-- Ruth 2:18 (Pym 57, 6848). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Tav, .Resh, .Alef],
    [.Het, .Mem, .Vav, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Tet, .He],
    [.Vav, .Tav, .Vav, .Tsadi, .Alef],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tav, .Resh, .He],
    [.Mem, .Shin, .Bet, .Ayin, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 57 ∧ verseTotal .Hebrew v0_39 = 6848 := ⟨rfl, rfl⟩

/-- Ruth 2:19 (Pym 95, 8767). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Het, .Mem, .Vav, .Tav, .He],
    [.Alef, .Yod, .Pe, .He],
    [.Lamed, .Qof, .Tet, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Nun, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Yod, .He, .Yod],
    [.Mem, .Kaf, .Yod, .Resh, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Het, .Mem, .Vav, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Ayin, .Zayin]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 95 ∧ verseTotal .Hebrew v0_40 = 8767 := ⟨rfl, rfl⟩

/-- Ruth 2:20 (Pym 84, 5367). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Lamed, .Kaf, .Lamed, .Tav, .He],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Lamed, .Nun, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Gimel, .Alef, .Lamed, .Nun, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 84 ∧ verseTotal .Hebrew v0_41 = 5367 := ⟨rfl, rfl⟩

/-- Ruth 2:21 (Pym 65, 4837). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Vav, .Tav],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod, .He],
    [.Gimel, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod],
    [.Tav, .Dalet, .Bet, .Qof, .Yod, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Tsadi, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 65 ∧ verseTotal .Hebrew v0_42 = 4837 := ⟨rfl, rfl⟩

/-- Ruth 2:22 (Pym 56, 4469). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Tav],
    [.Kaf, .Lamed, .Tav, .He],
    [.Tet, .Vav, .Bet],
    [.Bet, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef, .Yod],
    [.Ayin, .MemFinal],
    [.Nun, .Ayin, .Resh, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Het, .Resh]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 56 ∧ verseTotal .Hebrew v0_43 = 4469 := ⟨rfl, rfl⟩

/-- Ruth 2:23 (Pym 55, 5089). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Dalet, .Bet, .Qof],
    [.Bet, .Nun, .Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Ayin, .Zayin],
    [.Lamed, .Lamed, .Qof, .Tet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Tsadi, .Yod, .Resh],
    [.He, .Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Alef, .Tav],
    [.Het, .Mem, .Vav, .Tav, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 55 ∧ verseTotal .Hebrew v0_44 = 5089 := ⟨rfl, rfl⟩

/-- Ruth 3:1 (Pym 41, 2898). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Het, .Mem, .Vav, .Tav, .He],
    [.Bet, .Tav, .Yod],
    [.He, .Lamed, .Alef],
    [.Alef, .Bet, .Qof, .Shin],
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .Vav, .Het],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 41 ∧ verseTotal .Hebrew v0_45 = 2898 := ⟨rfl, rfl⟩

/-- Ruth 3:2 (Pym 57, 4878). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Lamed, .Alef],
    [.Bet, .Ayin, .Zayin],
    [.Mem, .Dalet, .Ayin, .Tav, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav, .Tav, .Yod, .Vav],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Zayin, .Resh, .He],
    [.Alef, .Tav],
    [.Gimel, .Resh, .NunFinal],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 57 ∧ verseTotal .Hebrew v0_46 = 4878 := ⟨rfl, rfl⟩

/-- Ruth 3:3 (Pym 59, 6359). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Tsadi, .Tav],
    [.Vav, .Samekh, .Kaf, .Tav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Shin, .Mem, .Lamed, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Tav, .Yod],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Dalet, .Ayin, .Yod],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 59 ∧ verseTotal .Hebrew v0_47 = 6359 := ⟨rfl, rfl⟩

/-- Ruth 3:4 (Pym 72, 6728). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Shin, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav],
    [.Mem, .Resh, .Gimel, .Lamed, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Yod, .NunFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 72 ∧ verseTotal .Hebrew v0_48 = 6728 := ⟨rfl, rfl⟩

/-- Ruth 3:5 (Pym 23, 2271). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Ayin, .Shin, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 23 ∧ verseTotal .Hebrew v0_49 = 2271 := ⟨rfl, rfl⟩

/-- Ruth 3:6 (Pym 27, 3175). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Dalet],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Tav, .He],
    [.Het, .Mem, .Vav, .Tav, .He]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 27 ∧ verseTotal .Hebrew v0_50 = 3175 := ⟨rfl, rfl⟩

/-- Ruth 3:7 (Pym 60, 4131). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Ayin, .Zayin],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Shin, .Kaf, .Bet],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Ayin, .Resh, .Mem, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Lamed, .Tet],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.Mem, .Resh, .Gimel, .Lamed, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Shin, .Kaf, .Bet]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 60 ∧ verseTotal .Hebrew v0_51 = 4131 := ⟨rfl, rfl⟩

/-- Ruth 3:8 (Pym 45, 3074). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Tsadi, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Lamed, .Pe, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Shin, .He],
    [.Shin, .Kaf, .Bet, .Tav],
    [.Mem, .Resh, .Gimel, .Lamed, .Tav, .Yod, .Vav]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 45 ∧ verseTotal .Hebrew v0_52 = 3074 := ⟨rfl, rfl⟩

/-- Ruth 3:9 (Pym 48, 4690). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Resh, .Vav, .Tav],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Pe, .Resh, .Shin, .Tav],
    [.Kaf, .Nun, .Pe, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .Lamed],
    [.Alef, .Tav, .He]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 48 ∧ verseTotal .Hebrew v0_53 = 4690 := ⟨rfl, rfl⟩

/-- Ruth 3:10 (Pym 73, 4913). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .Kaf, .He],
    [.Alef, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Yod],
    [.He, .Yod, .Tet, .Bet, .Tav],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Bet, .Het, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Dalet, .Lamed],
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Shin, .Yod, .Resh]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 73 ∧ verseTotal .Hebrew v0_54 = 4913 := ⟨rfl, rfl⟩

/-- Ruth 3:11 (Pym 54, 5213). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Kaf, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Tav],
    [.Het, .Yod, .Lamed],
    [.Alef, .Tav]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 54 ∧ verseTotal .Hebrew v0_55 = 5213 := ⟨rfl, rfl⟩

/-- Ruth 3:12 (Pym 37, 1669). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Shin],
    [.Gimel, .Alef, .Lamed],
    [.Qof, .Resh, .Vav, .Bet],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 37 ∧ verseTotal .Hebrew v0_56 = 1669 := ⟨rfl, rfl⟩

/-- Ruth 3:13 (Pym 72, 2334). -/
def v0_57 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Nun, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Lamed, .Gimel, .Alef, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Alef, .Lamed, .Tav, .Yod, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Kaf, .Bet, .Yod],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 72 ∧ verseTotal .Hebrew v0_57 = 2334 := ⟨rfl, rfl⟩

/-- Ruth 3:14 (Pym 63, 4809). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Kaf, .Bet],
    [.Mem, .Resh, .Gimel, .Lamed, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Bet, .Tet, .Resh, .Vav, .MemFinal],
    [.Yod, .Kaf, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He],
    [.He, .Alef, .Shin, .He],
    [.He, .Gimel, .Resh, .NunFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 63 ∧ verseTotal .Hebrew v0_58 = 4809 := ⟨rfl, rfl⟩

/-- Ruth 3:15 (Pym 62, 4330). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Bet, .Yod],
    [.He, .Mem, .Tet, .Pe, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Zayin, .Yod],
    [.Bet, .He],
    [.Vav, .Tav, .Alef, .Het, .Zayin],
    [.Bet, .He],
    [.Vav, .Yod, .Mem, .Dalet],
    [.Shin, .Shin],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 62 ∧ verseTotal .Hebrew v0_59 = 4330 := ⟨rfl, rfl⟩

/-- Ruth 3:16 (Pym 46, 4541). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Het, .Mem, .Vav, .Tav, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .He],
    [.He, .Alef, .Yod, .Shin]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 46 ∧ verseTotal .Hebrew v0_60 = 4541 := ⟨rfl, rfl⟩

/-- Ruth 3:17 (Pym 45, 4029). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Shin],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Yod],
    [.Resh, .Yod, .Qof, .MemFinal],
    [.Alef, .Lamed],
    [.Het, .Mem, .Vav, .Tav, .KafFinal]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 45 ∧ verseTotal .Hebrew v0_61 = 4029 := ⟨rfl, rfl⟩

/-- Ruth 3:18 (Pym 57, 4031). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Bet, .Yod],
    [.Bet, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Ayin, .Yod, .NunFinal],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Pe, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Qof, .Tet],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 57 ∧ verseTotal .Hebrew v0_62 = 4031 := ⟨rfl, rfl⟩

/-- Ruth 4:1 (Pym 68, 4401). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Zayin],
    [.Ayin, .Lamed, .He],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Gimel, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Zayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Samekh, .Vav, .Resh, .He],
    [.Shin, .Bet, .He],
    [.Pe, .He],
    [.Pe, .Lamed, .Nun, .Yod],
    [.Alef, .Lamed, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Vav, .Yod, .Shin, .Bet]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 68 ∧ verseTotal .Hebrew v0_63 = 4401 := ⟨rfl, rfl⟩

/-- Ruth 4:2 (Pym 37, 2566). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Bet, .Vav],
    [.Pe, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 37 ∧ verseTotal .Hebrew v0_64 = 2566 := ⟨rfl, rfl⟩

/-- Ruth 4:3 (Pym 53, 3085). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Gimel, .Alef, .Lamed],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Het, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Kaf, .Resh, .He],
    [.Nun, .Ayin, .Mem, .Yod],
    [.He, .Shin, .Bet, .He],
    [.Mem, .Shin, .Dalet, .He],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 53 ∧ verseTotal .Hebrew v0_65 = 3085 := ⟨rfl, rfl⟩

/-- Ruth 4:4 (Pym 111, 4137). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Gimel, .Lamed, .He],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Nun, .He],
    [.Nun, .Gimel, .Dalet],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Gimel, .Alef, .Lamed],
    [.Gimel, .Alef, .Lamed],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Alef, .Lamed],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Gimel, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Gimel, .Alef, .Lamed]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 111 ∧ verseTotal .Hebrew v0_66 = 4137 := ⟨rfl, rfl⟩

/-- Ruth 4:5 (Pym 70, 5910). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Zayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Qof, .Nun, .Vav, .Tav, .KafFinal],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Yod, .Dalet],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Mem, .Alef, .Tav],
    [.Resh, .Vav, .Tav],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod, .He],
    [.Alef, .Shin, .Tav],
    [.He, .Mem, .Tav],
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Mem, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 70 ∧ verseTotal .Hebrew v0_67 = 5910 := ⟨rfl, rfl⟩

/-- Ruth 4:6 (Pym 63, 3759). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Gimel, .Alef, .Vav, .Lamed],
    [.Lamed, .Yod],
    [.Pe, .NunFinal],
    [.Alef, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav, .Yod],
    [.Gimel, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Gimel, .Alef, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Gimel, .Alef, .Lamed]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 63 ∧ verseTotal .Hebrew v0_68 = 3759 := ⟨rfl, rfl⟩

/-- Ruth 4:7 (Pym 76, 5656). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Alef, .Vav, .Lamed, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Tav, .Mem, .Vav, .Resh, .He],
    [.Lamed, .Qof, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Ayin, .Lamed, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Tav, .Ayin, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 76 ∧ verseTotal .Hebrew v0_69 = 5656 := ⟨rfl, rfl⟩

/-- Ruth 4:8 (Pym 27, 1192). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Alef, .Lamed],
    [.Lamed, .Bet, .Ayin, .Zayin],
    [.Qof, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .PeFinal],
    [.Nun, .Ayin, .Lamed, .Vav]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 27 ∧ verseTotal .Hebrew v0_70 = 1192 := ⟨rfl, rfl⟩

/-- Ruth 4:9 (Pym 79, 4551). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Zayin],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Lamed, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Kaf, .Lamed, .Yod, .Vav, .NunFinal],
    [.Vav, .Mem, .Het, .Lamed, .Vav, .NunFinal],
    [.Mem, .Yod, .Dalet],
    [.Nun, .Ayin, .Mem, .Yod]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 79 ∧ verseTotal .Hebrew v0_71 = 4551 := ⟨rfl, rfl⟩

/-- Ruth 4:10 (Pym 90, 7525). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Tav],
    [.He, .Mem, .Alef, .Bet, .Yod, .He],
    [.Alef, .Shin, .Tav],
    [.Mem, .Het, .Lamed, .Vav, .NunFinal],
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Shin, .He],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Mem, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Tav],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Ayin, .Resh],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 90 ∧ verseTotal .Hebrew v0_72 = 7525 := ⟨rfl, rfl⟩

/-- Ruth 4:11 (Pym 108, 8761). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.He, .Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Resh, .Het, .Lamed],
    [.Vav, .Kaf, .Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Shin, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Yod, .Lamed],
    [.Bet, .Alef, .Pe, .Resh, .Tav, .He],
    [.Vav, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 108 ∧ verseTotal .Hebrew v0_73 = 8761 := ⟨rfl, rfl⟩

/-- Ruth 4:12 (Pym 60, 4757). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Bet, .Yod, .Tav],
    [.Pe, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Tav, .Mem, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .NunFinal],
    [.He, .Zayin, .Resh, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 60 ∧ verseTotal .Hebrew v0_74 = 4757 := ⟨rfl, rfl⟩

/-- Ruth 4:13 (Pym 51, 3358). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Ayin, .Zayin],
    [.Alef, .Tav],
    [.Resh, .Vav, .Tav],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He],
    [.He, .Resh, .Yod, .Vav, .NunFinal],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 51 ∧ verseTotal .Hebrew v0_75 = 3358 := ⟨rfl, rfl⟩

/-- Ruth 4:14 (Pym 59, 4162). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Shin, .Bet, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Gimel, .Alef, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 59 ∧ verseTotal .Hebrew v0_76 = 4162 := ⟨rfl, rfl⟩

/-- Ruth 4:15 (Pym 67, 5144). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Shin, .Yod, .Bet],
    [.Nun, .Pe, .Shin],
    [.Vav, .Lamed, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav, .KafFinal],
    [.Yod, .Lamed, .Dalet, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Alef],
    [.Tet, .Vav, .Bet, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .Bet, .Ayin, .He],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 67 ∧ verseTotal .Hebrew v0_77 = 5144 := ⟨rfl, rfl⟩

/-- Ruth 4:16 (Pym 36, 3354). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Nun, .Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Shin, .Tav, .He, .Vav],
    [.Bet, .Het, .Yod, .Qof, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Nun, .Tav]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 36 ∧ verseTotal .Hebrew v0_78 = 3354 := ⟨rfl, rfl⟩

/-- Ruth 4:17 (Pym 60, 4048). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Lamed, .Vav],
    [.He, .Shin, .Kaf, .Nun, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Lamed, .Nun, .Ayin, .Mem, .Yod],
    [.Vav, .Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Vav, .Bet, .Dalet],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Yod, .Shin, .Yod],
    [.Alef, .Bet, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 60 ∧ verseTotal .Hebrew v0_79 = 4048 := ⟨rfl, rfl⟩

/-- Ruth 4:18 (Pym 28, 2438). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Vav, .Tav],
    [.Pe, .Resh, .TsadiFinal],
    [.Pe, .Resh, .TsadiFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 28 ∧ verseTotal .Hebrew v0_80 = 2438 := ⟨rfl, rfl⟩

/-- Ruth 4:19 (Pym 31, 1934). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Resh, .MemFinal],
    [.Vav, .Resh, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 31 ∧ verseTotal .Hebrew v0_81 = 1934 := ⟨rfl, rfl⟩

/-- Ruth 4:20 (Pym 36, 2303). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Vav, .Nun, .Het, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 36 ∧ verseTotal .Hebrew v0_82 = 2303 := ⟨rfl, rfl⟩

/-- Ruth 4:21 (Pym 31, 1590). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .Vav, .NunFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Zayin],
    [.Vav, .Bet, .Ayin, .Zayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Bet, .Dalet]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 31 ∧ verseTotal .Hebrew v0_83 = 1590 := ⟨rfl, rfl⟩

/-- Ruth 4:22 (Pym 28, 1654). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Yod],
    [.Vav, .Yod, .Shin, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 28 ∧ verseTotal .Hebrew v0_84 = 1654 := ⟨rfl, rfl⟩
