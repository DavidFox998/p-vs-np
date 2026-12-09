/-!
# The Tapestry — Tanakh 09-2Sam, part 1 of 2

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


/-- 2 Samuel 1:1 (Pym 53, 3529). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Shin, .Bet],
    [.Mem, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Tsadi, .Qof, .Lamed, .Gimel],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 53 ∧ verseTotal .Hebrew v0_0 = 3529 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:2 (Pym 86, 4162). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Qof, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 86 ∧ verseTotal .Hebrew v0_1 = 4162 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:3 (Pym 44, 2306). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Mem, .Lamed, .Tet, .Tav, .Yod]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 44 ∧ verseTotal .Hebrew v0_2 = 2306 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:4 (Pym 89, 4403). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh],
    [.He, .Ayin, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Nun, .Pe, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Mem, .Tav, .Vav]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 89 ∧ verseTotal .Hebrew v0_3 = 4403 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:5 (Pym 46, 2632). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 46 ∧ verseTotal .Hebrew v0_4 = 2632 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:6 (Pym 78, 4733). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Nun, .Qof, .Resh, .Alef],
    [.Nun, .Qof, .Resh, .Yod, .Tav, .Yod],
    [.Bet, .He, .Resh],
    [.He, .Gimel, .Lamed, .Bet, .Ayin],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Vav, .He, .Nun, .He],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Ayin, .Lamed, .Yod],
    [.He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.He, .Dalet, .Bet, .Qof, .He, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 78 ∧ verseTotal .Hebrew v0_5 = 4733 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:7 (Pym 31, 1368). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 31 ∧ verseTotal .Hebrew v0_6 = 1368 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:8 (Pym 30, 1388). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 30 ∧ verseTotal .Hebrew v0_7 = 1388 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:9 (Pym 46, 2594). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Nun, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Mem, .Tav, .Tav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Het, .Zayin, .Nun, .Yod],
    [.He, .Shin, .Bet, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Yod]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 46 ∧ verseTotal .Hebrew v0_8 = 2594 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:10 (Pym 86, 4859). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Tav, .He, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Vav, .Alef, .Qof, .Het],
    [.He, .Nun, .Zayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Tsadi, .Ayin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Nun, .He]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 86 ∧ verseTotal .Hebrew v0_9 = 4859 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:11 (Pym 36, 2001). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 36 ∧ verseTotal .Hebrew v0_10 = 2001 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:12 (Pym 70, 3544). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Vav, .Yod, .Tsadi, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 70 ∧ verseTotal .Hebrew v0_11 = 3544 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:13 (Pym 50, 2348). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Resh],
    [.Ayin, .Mem, .Lamed, .Qof, .Yod],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 50 ∧ verseTotal .Hebrew v0_12 = 2348 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:14 (Pym 42, 2916). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Tav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 42 ∧ verseTotal .Hebrew v0_13 = 2916 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:15 (Pym 40, 2013). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Shin],
    [.Pe, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 40 ∧ verseTotal .Hebrew v0_14 = 2013 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:16 (Pym 54, 3287). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Dalet, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Kaf, .Yod],
    [.Pe, .Yod, .KafFinal],
    [.Ayin, .Nun, .He],
    [.Bet, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Shin, .Yod, .Het],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 54 ∧ verseTotal .Hebrew v0_15 = 3287 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:17 (Pym 37, 2336). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Nun, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Qof, .Yod, .Nun, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Vav]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 37 ∧ verseTotal .Hebrew v0_16 = 2336 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:18 (Pym 37, 2701). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Lamed, .Mem, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Qof, .Shin, .Tav],
    [.He, .Nun, .He],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Yod, .Shin, .Resh]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 37 ∧ verseTotal .Hebrew v0_17 = 2701 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:19 (Pym 33, 1752). -/
def v0_18 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Bet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Het, .Lamed, .Lamed],
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 33 ∧ verseTotal .Hebrew v0_18 = 1752 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:20 (Pym 64, 6547). -/
def v0_19 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Gimel, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Shin, .Resh, .Vav],
    [.Bet, .Het, .Vav, .Tsadi, .Tav],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Mem, .Het, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Ayin, .Lamed, .Zayin, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 64 ∧ verseTotal .Hebrew v0_19 = 6547 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:21 (Pym 67, 4313). -/
def v0_20 : VerseOf .Hebrew := [
    [.He, .Resh, .Yod],
    [.Bet, .Gimel, .Lamed, .Bet, .Ayin],
    [.Alef, .Lamed],
    [.Tet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Dalet, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .Tav],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Nun, .Gimel, .Ayin, .Lamed],
    [.Mem, .Gimel, .NunFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Mem, .Gimel, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Lamed, .Yod],
    [.Mem, .Shin, .Yod, .Het],
    [.Bet, .Shin, .Mem, .NunFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 67 ∧ verseTotal .Hebrew v0_20 = 4313 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:22 (Pym 55, 4111). -/
def v0_21 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Bet],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Qof, .Shin, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Vav, .Gimel],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Het, .Resh, .Bet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 55 ∧ verseTotal .Hebrew v0_21 = 4111 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:23 (Pym 63, 3782). -/
def v0_22 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Alef, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Ayin, .Yod, .Mem, .MemFinal],
    [.Bet, .Het, .Yod, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Mem, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Resh, .Dalet, .Vav],
    [.Mem, .Nun, .Shin, .Resh, .Yod, .MemFinal],
    [.Qof, .Lamed, .Vav],
    [.Mem, .Alef, .Resh, .Yod, .Vav, .Tav],
    [.Gimel, .Bet, .Resh, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 63 ∧ verseTotal .Hebrew v0_22 = 3782 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:24 (Pym 56, 3291). -/
def v0_23 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Kaf, .Yod, .Nun, .He],
    [.He, .Mem, .Lamed, .Bet, .Shin, .Kaf, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Ayin, .Dalet, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Dalet, .Yod],
    [.Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 56 ∧ verseTotal .Hebrew v0_23 = 3291 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:25 (Pym 39, 2175). -/
def v0_24 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod, .KafFinal],
    [.Het, .Lamed, .Lamed]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 39 ∧ verseTotal .Hebrew v0_24 = 2175 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:26 (Pym 48, 3527). -/
def v0_25 : VerseOf .Hebrew := [
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Het, .Yod],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Nun, .Ayin, .Mem, .Tav],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .He],
    [.Alef, .He, .Bet, .Tav, .KafFinal],
    [.Lamed, .Yod],
    [.Mem, .Alef, .He, .Bet, .Tav],
    [.Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 48 ∧ verseTotal .Hebrew v0_25 = 3527 := ⟨rfl, rfl⟩

/-- 2 Samuel 1:27 (Pym 27, 670). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 27 ∧ verseTotal .Hebrew v0_26 = 670 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:1 (Pym 85, 3202). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Ayin, .Lamed, .He],
    [.Bet, .Alef, .Het, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Nun, .He],
    [.Alef, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Bet, .Resh, .Nun, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 85 ∧ verseTotal .Hebrew v0_27 = 3202 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:2 (Pym 52, 3656). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .Vav],
    [.Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Lamed, .Yod, .Tav],
    [.Vav, .Alef, .Bet, .Yod, .Gimel, .Yod, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 52 ∧ verseTotal .Hebrew v0_28 = 3656 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:3 (Pym 41, 2721). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.He, .Ayin, .Lamed, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 41 ∧ verseTotal .Hebrew v0_29 = 2721 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:4 (Pym 79, 4884). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 79 ∧ verseTotal .Hebrew v0_30 = 4884 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:5 (Pym 89, 5660). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.He, .Het, .Samekh, .Dalet],
    [.He, .Zayin, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Tav, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 89 ∧ verseTotal .Hebrew v0_31 = 5660 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:6 (Pym 61, 4532). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 61 ∧ verseTotal .Hebrew v0_32 = 4532 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:7 (Pym 67, 3765). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Tav, .Het, .Zayin, .Qof, .Nun, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Mem, .Shin, .Het, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 67 ∧ verseTotal .Hebrew v0_33 = 3765 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:8 (Pym 51, 4410). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .He, .Vav],
    [.Mem, .Het, .Nun, .Yod, .MemFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 51 ∧ verseTotal .Hebrew v0_34 = 4410 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:9 (Pym 59, 2571). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Kaf, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Lamed, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 59 ∧ verseTotal .Hebrew v0_35 = 2571 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:10 (Pym 67, 4834). -/
def v0_36 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 67 ∧ verseTotal .Hebrew v0_36 = 4834 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:11 (Pym 57, 3696). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 57 ∧ verseTotal .Hebrew v0_37 = 3696 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:12 (Pym 41, 2480). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Vav, .Nun, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 41 ∧ verseTotal .Hebrew v0_38 = 2480 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:13 (Pym 78, 3097). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Vav, .Yod, .Pe, .Gimel, .Shin, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Mem, .Zayin, .He]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 78 ∧ verseTotal .Hebrew v0_39 = 3097 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:14 (Pym 53, 2236). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Nun, .Alef],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Het, .Qof, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Yod, .Qof, .Mem, .Vav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 53 ∧ verseTotal .Hebrew v0_40 = 2236 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:15 (Pym 59, 4544). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Lamed, .Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 59 ∧ verseTotal .Hebrew v0_41 = 4544 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:16 (Pym 70, 4058). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh, .Alef, .Shin],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Bet, .Tsadi, .Dalet],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 70 ∧ verseTotal .Hebrew v0_42 = 4058 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:17 (Pym 56, 2728). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Qof, .Shin, .He],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Nun, .Gimel, .PeFinal],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 56 ∧ verseTotal .Hebrew v0_43 = 2728 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:18 (Pym 65, 3930). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Vav, .Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Ayin, .Shin, .He, .Alef, .Lamed],
    [.Qof, .Lamed],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Kaf, .Alef, .Het, .Dalet],
    [.He, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 65 ∧ verseTotal .Hebrew v0_44 = 3930 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:19 (Pym 53, 2974). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tet, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.He, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 53 ∧ verseTotal .Hebrew v0_45 = 2974 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:20 (Pym 38, 2048). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Tav, .He],
    [.Zayin, .He],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 38 ∧ verseTotal .Hebrew v0_46 = 2048 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:21 (Pym 81, 3999). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Nun, .Tet, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Lamed, .KafFinal],
    [.Vav, .Alef, .Het, .Zayin],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Tsadi, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Lamed, .Samekh, .Vav, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 81 ∧ verseTotal .Hebrew v0_47 = 3999 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:22 (Pym 63, 2757). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Bet, .Nun, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Samekh, .Vav, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Lamed, .Mem, .He],
    [.Alef, .Kaf, .Kaf, .He],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Alef, .Shin, .Alef],
    [.Pe, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 63 ∧ verseTotal .Hebrew v0_48 = 2757 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:23 (Pym 102, 7062). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Lamed, .Samekh, .Vav, .Resh],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .Alef, .Het, .Resh, .Yod],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Het, .Mem, .Shin],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Tav, .Het, .Tav, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed],
    [.Shin, .MemFinal],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 102 ∧ verseTotal .Hebrew v0_49 = 7062 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:24 (Pym 71, 3808). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .He, .Shin, .Mem, .Shin],
    [.Bet, .Alef, .He],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Alef, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Gimel, .Yod, .Het],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 71 ∧ verseTotal .Hebrew v0_50 = 3808 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:25 (Pym 54, 3015). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Gimel, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Gimel, .Bet, .Ayin, .He],
    [.Alef, .Het, .Tav]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 54 ∧ verseTotal .Hebrew v0_51 = 3015 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:26 (Pym 86, 5222). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Nun, .Tsadi, .Het],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Het, .Resh, .Bet],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.Mem, .Resh, .He],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Alef, .Het, .Resh, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 86 ∧ verseTotal .Hebrew v0_52 = 5222 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:27 (Pym 55, 2338). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Het, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Mem, .He, .Bet, .Qof, .Resh],
    [.Nun, .Ayin, .Lamed, .He],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 55 ∧ verseTotal .Hebrew v0_53 = 2338 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:28 (Pym 60, 3057). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Ayin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Lamed, .Het, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 60 ∧ verseTotal .Hebrew v0_54 = 3057 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:29 (Pym 67, 3041). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Bet, .Tav, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Het, .Nun, .Yod, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 67 ∧ verseTotal .Hebrew v0_55 = 3041 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:30 (Pym 58, 4027). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Shin, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Tav, .Shin, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Lamed]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 58 ∧ verseTotal .Hebrew v0_56 = 4027 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:31 (Pym 45, 3441). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.He, .Kaf, .Vav],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Bet, .Alef, .Nun, .Shin, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tav, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 45 ∧ verseTotal .Hebrew v0_57 = 3441 := ⟨rfl, rfl⟩

/-- 2 Samuel 2:32 (Pym 71, 3927). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .He, .Vav],
    [.Bet, .Qof, .Bet, .Resh],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 71 ∧ verseTotal .Hebrew v0_58 = 3927 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:1 (Pym 63, 3226). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Resh, .Kaf, .He],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Het, .Zayin, .Qof],
    [.Vav, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 63 ∧ verseTotal .Hebrew v0_59 = 3226 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:2 (Pym 48, 1814). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Kaf, .Vav, .Resh, .Vav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .Alef, .Het, .Yod, .Nun, .Ayin, .MemFinal],
    [.He, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed, .Tav]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 48 ∧ verseTotal .Hebrew v0_60 = 1814 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:3 (Pym 59, 4322). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Nun, .He, .Vav],
    [.Kaf, .Lamed, .Alef, .Bet],
    [.Lamed, .Alef, .Bet, .Yod, .Gimel, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Nun, .Bet, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod],
    [.Vav, .He, .Shin, .Lamed, .Shin, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Bet, .Tav],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Shin, .Vav, .Resh]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 59 ∧ verseTotal .Hebrew v0_61 = 4322 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:4 (Pym 37, 1733). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Gimel, .Yod, .Tav],
    [.Vav, .He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tet, .Lamed]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 37 ∧ verseTotal .Hebrew v0_62 = 1733 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:5 (Pym 38, 2592). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Shin, .Yod],
    [.Yod, .Tav, .Resh, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed, .He],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 38 ∧ verseTotal .Hebrew v0_63 = 2592 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:6 (Pym 56, 3472). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.He, .Yod, .He],
    [.Mem, .Tav, .Het, .Zayin, .Qof],
    [.Bet, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 56 ∧ verseTotal .Hebrew v0_64 = 3472 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:7 (Pym 52, 3466). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Pe, .Lamed, .Gimel, .Shin],
    [.Vav, .Shin, .Mem, .He],
    [.Resh, .Tsadi, .Pe, .He],
    [.Bet, .Tav],
    [.Alef, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Pe, .Yod, .Lamed, .Gimel, .Shin],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 52 ∧ verseTotal .Hebrew v0_65 = 3466 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:8 (Pym 121, 6983). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Alef, .Bet, .Nun, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Resh, .Alef, .Shin],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Mem, .Tsadi, .Yod, .Tav, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Pe, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 121 ∧ verseTotal .Hebrew v0_66 = 6983 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:9 (Pym 53, 2561). -/
def v0_67 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Nun, .Resh],
    [.Vav, .Kaf, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 53 ∧ verseTotal .Hebrew v0_67 = 2561 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:10 (Pym 61, 3459). -/
def v0_68 : VerseOf .Hebrew := [
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 61 ∧ verseTotal .Hebrew v0_68 = 3459 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:11 (Pym 32, 2448). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Yod, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 32 ∧ verseTotal .Hebrew v0_69 = 2448 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:12 (Pym 77, 5558). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Nun, .Resh],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Tav, .Het, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Resh, .Tav, .He],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .He, .Samekh, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 77 ∧ verseTotal .Hebrew v0_70 = 5558 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:13 (Pym 95, 7273). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tet, .Vav, .Bet],
    [.Alef, .Nun, .Yod],
    [.Alef, .Kaf, .Resh, .Tav],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Bet, .Alef, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 95 ∧ verseTotal .Hebrew v0_71 = 7273 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:14 (Pym 72, 7347). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Shin, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Alef, .He],
    [.Ayin, .Resh, .Lamed, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 72 ∧ verseTotal .Hebrew v0_72 = 7347 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:15 (Pym 36, 2655). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Lamed, .Tet, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Lamed, .Vav, .Shin]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 36 ∧ verseTotal .Hebrew v0_73 = 2655 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:16 (Pym 53, 2673). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Yod, .Shin, .He],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Bet, .Kaf, .He],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Ayin, .Dalet],
    [.Bet, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Lamed, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Vav, .Yod, .Shin, .Bet]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 53 ∧ verseTotal .Hebrew v0_74 = 2673 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:17 (Pym 63, 4468). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 63 ∧ verseTotal .Hebrew v0_75 = 4468 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:18 (Pym 71, 4131). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 71 ∧ verseTotal .Hebrew v0_76 = 4131 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:19 (Pym 86, 4114). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Bet, .Nun, .Resh],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 86 ∧ verseTotal .Hebrew v0_77 = 4114 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:20 (Pym 61, 4790). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Bet, .Nun, .Resh],
    [.Vav, .Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .Tav, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 61 ∧ verseTotal .Hebrew v0_78 = 4790 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:21 (Pym 104, 7208). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Qof, .Vav, .Mem, .He],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Qof, .Bet, .Tsadi, .He],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Mem, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 104 ∧ verseTotal .Hebrew v0_79 = 7208 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:22 (Pym 74, 2584). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Bet, .Alef],
    [.Mem, .He, .Gimel, .Dalet, .Vav, .Dalet],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.Resh, .Bet],
    [.Ayin, .Mem, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 74 ∧ verseTotal .Hebrew v0_80 = 2584 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:23 (Pym 67, 2938). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 67 ∧ verseTotal .Hebrew v0_81 = 2938 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:24 (Pym 57, 2586). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.He, .Nun, .He],
    [.Bet, .Alef],
    [.Alef, .Bet, .Nun, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Shin, .Lamed, .Het, .Tav, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 57 ∧ verseTotal .Hebrew v0_82 = 2586 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:25 (Pym 61, 6190). -/
def v0_83 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Kaf, .Yod],
    [.Lamed, .Pe, .Tav, .Tav, .KafFinal],
    [.Bet, .Alef],
    [.Vav, .Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Bet, .Vav, .Alef, .KafFinal],
    [.Vav, .Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 61 ∧ verseTotal .Hebrew v0_83 = 6190 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:26 (Pym 58, 2641). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Bet, .Vav, .Resh],
    [.He, .Samekh, .Resh, .He],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 58 ∧ verseTotal .Hebrew v0_84 = 2641 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:27 (Pym 69, 4582). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Nun, .Resh],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Tet, .He, .Vav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .Yod],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Shin, .MemFinal],
    [.He, .Het, .Mem, .Shin],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Dalet, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 69 ∧ verseTotal .Hebrew v0_85 = 4582 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:28 (Pym 59, 2858). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Qof, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .Tav, .Yod],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Dalet, .Mem, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 59 ∧ verseTotal .Hebrew v0_86 = 2858 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:29 (Pym 72, 3778). -/
def v0_87 : VerseOf .Hebrew := [
    [.Yod, .Het, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Zayin, .Bet],
    [.Vav, .Mem, .Tsadi, .Resh, .Ayin],
    [.Vav, .Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Pe, .Lamed, .KafFinal],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Het, .Samekh, .Resh],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 72 ∧ verseTotal .Hebrew v0_87 = 3778 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:30 (Pym 57, 3061). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Resh, .Gimel, .Vav],
    [.Lamed, .Alef, .Bet, .Nun, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Shin, .He, .Alef, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 57 ∧ verseTotal .Hebrew v0_88 = 3061 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:31 (Pym 79, 3586). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Qof, .Resh, .Ayin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Het, .Gimel, .Resh, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Vav, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Tet, .He]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 79 ∧ verseTotal .Hebrew v0_89 = 3586 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:32 (Pym 55, 3034). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Bet, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 55 ∧ verseTotal .Hebrew v0_90 = 3034 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:33 (Pym 36, 2114). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Nun, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Nun, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Mem, .Vav, .Tav],
    [.Nun, .Bet, .Lamed],
    [.Yod, .Mem, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Resh]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 36 ∧ verseTotal .Hebrew v0_91 = 2114 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:34 (Pym 68, 4174). -/
def v0_92 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Resh, .Vav, .Tav],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Lamed, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Gimel, .Shin, .Vav],
    [.Kaf, .Nun, .Pe, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Nun, .Pe, .Lamed, .Tav],
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Bet, .Kaf, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 68 ∧ verseTotal .Hebrew v0_92 = 4174 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:35 (Pym 94, 4105). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .He, .Bet, .Resh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Alef, .Tet, .Ayin, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 94 ∧ verseTotal .Hebrew v0_93 = 4105 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:36 (Pym 49, 2001). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Kaf, .Yod, .Resh, .Vav],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 49 ∧ verseTotal .Hebrew v0_94 = 2001 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:37 (Pym 54, 2990). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Mem, .He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 54 ∧ verseTotal .Hebrew v0_95 = 2990 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:38 (Pym 49, 2357). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Resh],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Nun, .Pe, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 49 ∧ verseTotal .Hebrew v0_96 = 2357 := ⟨rfl, rfl⟩

/-- 2 Samuel 3:39 (Pym 67, 4021). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Resh, .KafFinal],
    [.Vav, .Mem, .Shin, .Vav, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Qof, .Shin, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .He],
    [.He, .Resh, .Ayin, .He],
    [.Kaf, .Resh, .Ayin, .Tav, .Vav]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 67 ∧ verseTotal .Hebrew v0_97 = 4021 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:1 (Pym 47, 2828). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Pe, .Vav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Bet, .He, .Lamed, .Vav]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 47 ∧ verseTotal .Hebrew v0_98 = 2828 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:2 (Pym 89, 6046). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Gimel, .Dalet, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Ayin, .Nun, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Nun, .Yod],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.He, .Bet, .Alef, .Resh, .Tav, .Yod],
    [.Mem, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Bet, .Alef, .Resh, .Vav, .Tav],
    [.Tav, .Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 89 ∧ verseTotal .Hebrew v0_99 = 6046 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:3 (Pym 38, 2130). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het, .Vav],
    [.He, .Bet, .Alef, .Resh, .Tav, .Yod, .MemFinal],
    [.Gimel, .Tav, .Yod, .Mem, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 38 ∧ verseTotal .Hebrew v0_100 = 2130 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:4 (Pym 108, 7697). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Bet, .Bet, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Vav, .Tav, .Shin, .Alef, .He, .Vav],
    [.Alef, .Mem, .Nun, .Tav, .Vav],
    [.Vav, .Tav, .Nun, .Samekh],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Pe, .Zayin, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Vav, .Yod, .Pe, .Samekh, .Het],
    [.Vav, .Shin, .Mem, .Vav],
    [.Mem, .Pe, .Yod, .Bet, .Shin, .Tav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 108 ∧ verseTotal .Hebrew v0_101 = 7697 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:5 (Pym 68, 4466). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.He, .Bet, .Alef, .Resh, .Tav, .Yod],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Ayin, .Nun, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Het, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Mem, .Shin, .Kaf, .Bet],
    [.He, .Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 68 ∧ verseTotal .Hebrew v0_102 = 4466 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:6 (Pym 53, 2159). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Tav, .Vav, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Qof, .Het, .Yod],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Het, .Mem, .Shin],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Vav, .Bet, .Ayin, .Nun, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Nun, .Mem, .Lamed, .Tet, .Vav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 53 ∧ verseTotal .Hebrew v0_103 = 2159 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:7 (Pym 85, 5379). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .Vav],
    [.Bet, .Het, .Dalet, .Resh],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 85 ∧ verseTotal .Hebrew v0_104 = 5379 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:8 (Pym 112, 8452). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Resh, .Alef, .Shin],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Yod, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Qof, .Mem, .Vav, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Mem, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Mem, .Zayin, .Resh, .Ayin, .Vav]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 112 ∧ verseTotal .Hebrew v0_105 = 8452 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:9 (Pym 68, 4500). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Nun, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.He, .Bet, .Alef, .Resh, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 68 ∧ verseTotal .Hebrew v0_106 = 4500 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:10 (Pym 72, 4358). -/
def v0_107 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .Bet, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Zayin, .He],
    [.Bet, .Vav],
    [.Vav, .Alef, .He, .Resh, .Gimel, .He, .Vav],
    [.Bet, .Tsadi, .Qof, .Lamed, .Gimel],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Bet, .Shin, .Resh, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 72 ∧ verseTotal .Hebrew v0_107 = 4358 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:11 (Pym 77, 6176). -/
def v0_108 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Mem, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 77 ∧ verseTotal .Hebrew v0_108 = 6176 := ⟨rfl, rfl⟩

/-- 2 Samuel 4:12 (Pym 98, 6905). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Alef, .Shin],
    [.Alef, .Yod, .Shin],
    [.Bet, .Shin, .Tav],
    [.Lamed, .Qof, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Bet, .Qof, .Bet, .Resh],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 98 ∧ verseTotal .Hebrew v0_109 = 6905 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:1 (Pym 55, 2761). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Vav],
    [.Ayin, .Tsadi, .Mem, .KafFinal],
    [.Vav, .Bet, .Shin, .Resh, .KafFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 55 ∧ verseTotal .Hebrew v0_110 = 2761 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:2 (Pym 106, 8690). -/
def v0_111 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.He, .Yod, .Yod, .Tav, .He],
    [.Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Vav, .He, .Mem, .Bet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 106 ∧ verseTotal .Hebrew v0_111 = 8690 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:3 (Pym 83, 4622). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 83 ∧ verseTotal .Hebrew v0_112 = 4622 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:4 (Pym 30, 1967). -/
def v0_113 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 30 ∧ verseTotal .Hebrew v0_113 = 1967 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:5 (Pym 70, 5315). -/
def v0_114 : VerseOf .Hebrew := [
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 70 ∧ verseTotal .Hebrew v0_114 = 5315 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:6 (Pym 95, 4225). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Yod, .Bet, .Samekh, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Samekh, .Yod, .Resh, .KafFinal],
    [.He, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 95 ∧ verseTotal .Hebrew v0_115 = 4225 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:7 (Pym 27, 1485). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Dalet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 27 ∧ verseTotal .Hebrew v0_116 = 1485 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:8 (Pym 90, 4484). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Yod, .Bet, .Samekh, .Yod],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Tsadi, .Nun, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Samekh, .Het, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .Alef, .Vav],
    [.Nun, .Pe, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Pe, .Samekh, .Het],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 90 ∧ verseTotal .Hebrew v0_117 = 4484 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:9 (Pym 48, 1870). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Mem, .Tsadi, .Dalet, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Bet, .Yod, .Tav, .He]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 48 ∧ verseTotal .Hebrew v0_118 = 1870 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:10 (Pym 33, 883). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 33 ∧ verseTotal .Hebrew v0_119 = 883 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:11 (Pym 64, 3713). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Shin, .Yod],
    [.Ayin, .TsadiFinal],
    [.Vav, .Het, .Resh, .Shin, .Yod],
    [.Alef, .Bet, .NunFinal],
    [.Qof, .Yod, .Resh],
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 64 ∧ verseTotal .Hebrew v0_120 = 3713 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:12 (Pym 54, 2872). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Nun, .Shin, .Alef],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 54 ∧ verseTotal .Hebrew v0_121 = 2872 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:13 (Pym 63, 2999). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Alef, .Vav],
    [.Mem, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 63 ∧ verseTotal .Hebrew v0_122 = 2999 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:14 (Pym 41, 3130). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Vav, .Shin, .Vav, .Bet, .Bet],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Shin, .Lamed, .Mem, .He]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 41 ∧ verseTotal .Hebrew v0_123 = 3130 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:15 (Pym 21, 964). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Nun, .Pe, .Gimel],
    [.Vav, .Yod, .Pe, .Yod, .Ayin]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 21 ∧ verseTotal .Hebrew v0_124 = 964 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:16 (Pym 20, 744). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 20 ∧ verseTotal .Hebrew v0_125 = 744 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:17 (Pym 76, 5572). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .Dalet, .He]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 76 ∧ verseTotal .Hebrew v0_126 = 5572 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:18 (Pym 25, 1799). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Nun, .Tet, .Shin, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 25 ∧ verseTotal .Hebrew v0_127 = 1799 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:19 (Pym 77, 5299). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Tav, .Tav, .Nun, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 77 ∧ verseTotal .Hebrew v0_128 = 5299 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:20 (Pym 80, 4255). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Pe, .Resh, .TsadiFinal],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 80 ∧ verseTotal .Hebrew v0_129 = 4255 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:21 (Pym 30, 1803). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .Vav]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 30 ∧ verseTotal .Hebrew v0_130 = 1803 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:22 (Pym 34, 2562). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Nun, .Tet, .Shin, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 34 ∧ verseTotal .Hebrew v0_131 = 2562 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:23 (Pym 51, 2217). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .He],
    [.He, .Samekh, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Bet, .Kaf, .Alef, .Yod, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 51 ∧ verseTotal .Hebrew v0_132 = 2217 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:24 (Pym 67, 4247). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Mem, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Ayin, .Dalet, .He],
    [.Bet, .Resh, .Alef, .Shin, .Yod],
    [.He, .Bet, .Kaf, .Alef, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.Tav, .Het, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 67 ∧ verseTotal .Hebrew v0_133 = 4247 := ⟨rfl, rfl⟩

/-- 2 Samuel 5:25 (Pym 44, 2843). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .KafFinal],
    [.Gimel, .Zayin, .Resh]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 44 ∧ verseTotal .Hebrew v0_134 = 2843 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:1 (Pym 32, 2251). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Het, .Vav, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 32 ∧ verseTotal .Hebrew v0_135 = 2251 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:2 (Pym 87, 5929). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Bet, .Ayin, .Lamed, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Shin, .Bet],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 87 ∧ verseTotal .Hebrew v0_136 = 5929 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:3 (Pym 86, 4066). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Ayin, .Zayin, .Alef],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Nun, .He, .Gimel, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Het, .Dalet, .Shin, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 86 ∧ verseTotal .Hebrew v0_137 = 4066 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:4 (Pym 53, 2408). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .He, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 53 ∧ verseTotal .Hebrew v0_138 = 2408 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:5 (Pym 78, 4501). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Nun, .Ayin, .Nun, .Ayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Lamed, .Tsadi, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 78 ∧ verseTotal .Hebrew v0_139 = 4501 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:6 (Pym 51, 2021). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Resh, .NunFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Zayin, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Het, .Zayin],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Tet, .Vav],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 51 ∧ verseTotal .Hebrew v0_140 = 2021 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:7 (Pym 50, 2582). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Zayin, .He],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Shin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 50 ∧ verseTotal .Hebrew v0_141 = 2582 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:8 (Pym 56, 2873). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Resh, .TsadiFinal],
    [.Bet, .Ayin, .Zayin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Pe, .Resh, .TsadiFinal],
    [.Ayin, .Zayin, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 56 ∧ verseTotal .Hebrew v0_142 = 2873 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:9 (Pym 44, 1364). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 44 ∧ verseTotal .Hebrew v0_143 = 1364 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:10 (Pym 58, 2496). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Tet, .He, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.He, .Gimel, .Tav, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 58 ∧ verseTotal .Hebrew v0_144 = 2496 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:11 (Pym 60, 4210). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Gimel, .Tav, .Yod],
    [.Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 60 ∧ verseTotal .Hebrew v0_145 = 4210 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:12 (Pym 102, 5399). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Shin, .Mem, .Het, .He]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 102 ∧ verseTotal .Hebrew v0_146 = 5399 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:13 (Pym 43, 2490). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Tsadi, .Ayin, .Dalet, .Vav],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Shin, .He],
    [.Tsadi, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Shin, .Vav, .Resh],
    [.Vav, .Mem, .Resh, .Yod, .Alef]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 43 ∧ verseTotal .Hebrew v0_147 = 2490 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:14 (Pym 36, 1159). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Mem, .Kaf, .Resh, .Kaf, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Zayin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Het, .Gimel, .Vav, .Resh],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Bet, .Dalet]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 36 ∧ verseTotal .Hebrew v0_148 = 1159 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:15 (Pym 45, 3316). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 45 ∧ verseTotal .Hebrew v0_149 = 3316 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:16 (Pym 85, 4584). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Shin, .Qof, .Pe, .He],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Pe, .Zayin, .Zayin],
    [.Vav, .Mem, .Kaf, .Resh, .Kaf, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Bet, .Zayin],
    [.Lamed, .Vav],
    [.Bet, .Lamed, .Bet, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 85 ∧ verseTotal .Hebrew v0_150 = 4584 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:17 (Pym 73, 3767). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tsadi, .Gimel, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .He, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .He],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 73 ∧ verseTotal .Hebrew v0_151 = 3767 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:18 (Pym 47, 2799). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Vav, .He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 47 ∧ verseTotal .Hebrew v0_152 = 2799 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:19 (Pym 81, 5725). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Het, .Lamed, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Alef, .Shin, .Pe, .Resh],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Shin, .Yod, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 81 ∧ verseTotal .Hebrew v0_153 = 5725 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:20 (Pym 107, 7629). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Gimel, .Lamed, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Mem, .He, .Vav, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Kaf, .He, .Gimel, .Lamed, .Vav, .Tav],
    [.Nun, .Gimel, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Dalet],
    [.He, .Resh, .Qof, .Yod, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 107 ∧ verseTotal .Hebrew v0_154 = 7629 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:21 (Pym 83, 4809). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Yod, .Kaf, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Bet, .Yod],
    [.Mem, .Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Tsadi, .Vav, .Tav],
    [.Alef, .Tav, .Yod],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Het, .Qof, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 83 ∧ verseTotal .Hebrew v0_155 = 4809 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:22 (Pym 51, 4014). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Lamed, .Tav, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Shin, .Pe, .Lamed],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Alef, .Mem, .He, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Ayin, .Mem, .MemFinal],
    [.Alef, .Kaf, .Bet, .Dalet, .He]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 51 ∧ verseTotal .Hebrew v0_156 = 4014 := ⟨rfl, rfl⟩

/-- 2 Samuel 6:23 (Pym 31, 1586). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .He],
    [.Yod, .Lamed, .Dalet],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .He]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 31 ∧ verseTotal .Hebrew v0_157 = 1586 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:1 (Pym 42, 1262). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Nun, .Yod, .Het],
    [.Lamed, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 42 ∧ verseTotal .Hebrew v0_158 = 1262 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:2 (Pym 65, 3673). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Resh, .Alef, .He],
    [.Nun, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 65 ∧ verseTotal .Hebrew v0_159 = 3673 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:3 (Pym 38, 2101). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 38 ∧ verseTotal .Hebrew v0_160 = 2101 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:4 (Pym 33, 1190). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 33 ∧ verseTotal .Hebrew v0_161 = 1190 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:5 (Pym 45, 3213). -/
def v0_162 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Tav, .He],
    [.Tav, .Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Bet, .Tav, .Yod]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 45 ∧ verseTotal .Hebrew v0_162 = 3213 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:6 (Pym 69, 4398). -/
def v0_163 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Alef, .He, .Lamed],
    [.Vav, .Bet, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 69 ∧ verseTotal .Hebrew v0_163 = 4398 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:7 (Pym 96, 8956). -/
def v0_164 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 96 ∧ verseTotal .Hebrew v0_164 = 8956 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:8 (Pym 77, 4657). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Vav, .He],
    [.Mem, .Alef, .Het, .Resh],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 77 ∧ verseTotal .Hebrew v0_165 = 4657 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:9 (Pym 67, 4956). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Vav, .Alef, .Kaf, .Resh, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Shin, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 67 ∧ verseTotal .Hebrew v0_166 = 4956 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:10 (Pym 77, 5774). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Kaf, .NunFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Gimel, .Zayin],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Yod, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 77 ∧ verseTotal .Hebrew v0_167 = 5774 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:11 (Pym 74, 4083). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Nun, .Yod, .Het, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 74 ∧ verseTotal .Hebrew v0_168 = 4083 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:12 (Pym 67, 5487). -/
def v0_169 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Vav, .Shin, .Kaf, .Bet, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Qof, .Yod, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Ayin, .Yod, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 67 ∧ verseTotal .Hebrew v0_169 = 5487 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:13 (Pym 37, 2645). -/
def v0_170 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Vav, .Kaf, .Nun, .Nun, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 37 ∧ verseTotal .Hebrew v0_170 = 2645 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:14 (Pym 62, 2728). -/
def v0_171 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .Ayin, .Vav, .Tav, .Vav],
    [.Vav, .He, .Kaf, .Het, .Tav, .Yod, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Gimel, .Ayin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 62 ∧ verseTotal .Hebrew v0_171 = 2728 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:15 (Pym 45, 3620). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Het, .Samekh, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Samekh, .Resh, .Tav, .Yod],
    [.Mem, .Ayin, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Samekh, .Resh, .Tav, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 45 ∧ verseTotal .Hebrew v0_172 = 3620 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:16 (Pym 45, 2022). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .NunFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Mem, .Mem, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 45 ∧ verseTotal .Hebrew v0_173 = 2022 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:17 (Pym 39, 1372). -/
def v0_174 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Kaf, .Kaf, .Lamed],
    [.He, .Het, .Zayin, .Yod, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 39 ∧ verseTotal .Hebrew v0_174 = 1372 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:18 (Pym 63, 2256). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .Yod],
    [.Bet, .Yod, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Alef, .Tav, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.He, .Lamed, .MemFinal]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 63 ∧ verseTotal .Hebrew v0_175 = 2256 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:19 (Pym 67, 4445). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Tet, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 67 ∧ verseTotal .Hebrew v0_176 = 4445 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:20 (Pym 44, 2092). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 44 ∧ verseTotal .Hebrew v0_177 = 2092 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:21 (Pym 44, 2903). -/
def v0_178 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Bet, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Vav, .Dalet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 44 ∧ verseTotal .Hebrew v0_178 = 2903 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:22 (Pym 57, 2636). -/
def v0_179 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .Vav, .Lamed, .Tav, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 57 ∧ verseTotal .Hebrew v0_179 = 2636 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:23 (Pym 112, 7045). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Dalet, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Nun, .Resh, .Alef, .Vav, .Tav],
    [.Lamed, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav],
    [.Lamed, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 112 ∧ verseTotal .Hebrew v0_180 = 7045 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:24 (Pym 50, 3118). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .KafFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Yod, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 50 ∧ verseTotal .Hebrew v0_181 = 3118 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:25 (Pym 58, 4504). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .Qof, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 58 ∧ verseTotal .Hebrew v0_182 = 4504 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:26 (Pym 63, 3030). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 63 ∧ verseTotal .Hebrew v0_183 = 3030 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:27 (Pym 87, 6148). -/
def v0_184 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Lamed, .Yod, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Zayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Tsadi, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 87 ∧ verseTotal .Hebrew v0_184 = 6148 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:28 (Pym 59, 3375). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Alef, .Mem, .Tav],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 59 ∧ verseTotal .Hebrew v0_185 = 3375 := ⟨rfl, rfl⟩

/-- 2 Samuel 7:29 (Pym 76, 5214). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Vav, .Alef, .Lamed],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Mem, .Bet, .Resh, .Kaf, .Tav, .KafFinal],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 76 ∧ verseTotal .Hebrew v0_186 = 5214 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:1 (Pym 56, 3784). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Yod, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tav, .Gimel],
    [.He, .Alef, .Mem, .He],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 56 ∧ verseTotal .Hebrew v0_187 = 3784 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:2 (Pym 89, 4416). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Mem, .Dalet, .Dalet, .MemFinal],
    [.Bet, .Het, .Bet, .Lamed],
    [.He, .Shin, .Kaf, .Bet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Mem, .Dalet, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Vav, .Mem, .Lamed, .Alef],
    [.He, .Het, .Bet, .Lamed],
    [.Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Vav, .Tav, .He, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Mem, .Nun, .Het, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 89 ∧ verseTotal .Hebrew v0_188 = 4416 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:3 (Pym 43, 2278). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Resh, .Het, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Nun, .He, .Resh]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 43 ∧ verseTotal .Hebrew v0_189 = 2278 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:4 (Pym 75, 5181). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Yod, .Ayin, .Qof, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Vav, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Alef, .He],
    [.Resh, .Kaf, .Bet]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 75 ∧ verseTotal .Hebrew v0_190 = 5181 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:5 (Pym 55, 3655). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Resh, .MemFinal],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Lamed, .He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 55 ∧ verseTotal .Hebrew v0_191 = 3655 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:6 (Pym 68, 4016). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Dalet, .Mem, .Shin, .Qof],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Nun, .Vav, .Shin, .Alef, .Yod],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 68 ∧ verseTotal .Hebrew v0_192 = 4016 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:7 (Pym 47, 2491). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Tet, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 47 ∧ verseTotal .Hebrew v0_193 = 2491 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:8 (Pym 41, 2555). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Tet, .Het],
    [.Vav, .Mem, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Resh, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Lamed, .Qof, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Nun, .Het, .Shin, .Tav],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 41 ∧ verseTotal .Hebrew v0_194 = 2555 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:9 (Pym 35, 2307). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Tav, .Ayin, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Mem, .Tav],
    [.Kaf, .Yod],
    [.He, .Kaf, .He],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 35 ∧ verseTotal .Hebrew v0_195 = 2307 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:10 (Pym 116, 6652). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Tav, .Ayin, .Yod],
    [.Alef, .Tav],
    [.Yod, .Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Alef, .Lamed],
    [.Lamed, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Bet, .Resh, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Tav, .Ayin, .Yod],
    [.He, .Yod, .He],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.He, .Yod, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 116 ∧ verseTotal .Hebrew v0_196 = 6652 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:11 (Pym 55, 3265). -/
def v0_197 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Bet, .Shin]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 55 ∧ verseTotal .Hebrew v0_197 = 3265 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:12 (Pym 56, 2993). -/
def v0_198 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Resh, .MemFinal],
    [.Vav, .Mem, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Mem, .Shin, .Lamed, .Lamed],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Resh, .Het, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 56 ∧ verseTotal .Hebrew v0_198 = 2993 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:13 (Pym 42, 3345). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Bet, .Vav],
    [.Mem, .He, .Kaf, .Vav, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Mem, .Lamed, .Het],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 42 ∧ verseTotal .Hebrew v0_199 = 3345 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:14 (Pym 70, 2979). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Shin, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 70 ∧ verseTotal .Hebrew v0_200 = 2979 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:15 (Pym 42, 2061). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 42 ∧ verseTotal .Hebrew v0_201 = 2061 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:16 (Pym 38, 1390). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Lamed, .Vav, .Dalet],
    [.Mem, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 38 ∧ verseTotal .Hebrew v0_202 = 1390 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:17 (Pym 41, 2066). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Samekh, .Vav, .Pe, .Resh]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 41 ∧ verseTotal .Hebrew v0_203 = 2066 := ⟨rfl, rfl⟩

/-- 2 Samuel 8:18 (Pym 41, 1636). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Vav]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 41 ∧ verseTotal .Hebrew v0_204 = 1636 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:1 (Pym 53, 4003). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.He, .Kaf, .Yod],
    [.Yod, .Shin],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Vav, .Tav, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 53 ∧ verseTotal .Hebrew v0_205 = 4003 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:2 (Pym 63, 2986). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Shin, .Mem, .Vav],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Tav, .He],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 63 ∧ verseTotal .Hebrew v0_206 = 2986 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:3 (Pym 78, 3851). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Pe, .Samekh],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Nun, .Kaf, .He],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 78 ∧ verseTotal .Hebrew v0_207 = 3851 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:4 (Pym 59, 2183). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .Pe, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Alef, .Lamed],
    [.Bet, .Lamed, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 59 ∧ verseTotal .Hebrew v0_208 = 2183 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:5 (Pym 39, 1805). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Alef, .Lamed],
    [.Mem, .Lamed, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 39 ∧ verseTotal .Hebrew v0_209 = 1805 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:6 (Pym 71, 4476). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 71 ∧ verseTotal .Hebrew v0_210 = 4476 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:7 (Pym 91, 6562). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Dalet, .He],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 91 ∧ verseTotal .Hebrew v0_211 = 6562 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:8 (Pym 40, 2858). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Pe, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Lamed, .Bet],
    [.He, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Mem, .Vav, .Nun, .Yod]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 40 ∧ verseTotal .Hebrew v0_212 = 2858 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:9 (Pym 64, 3976). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Nun, .Ayin, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 64 ∧ verseTotal .Hebrew v0_213 = 3976 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:10 (Pym 113, 6310). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Lamed, .Tsadi, .Yod, .Bet, .Alef],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 113 ∧ verseTotal .Hebrew v0_214 = 6310 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:11 (Pym 78, 3979). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Vav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Mem, .Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 78 ∧ verseTotal .Hebrew v0_215 = 3979 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:12 (Pym 47, 3409). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Bet, .NunFinal],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Mem, .Yod, .Kaf, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet],
    [.Bet, .Yod, .Tav],
    [.Tsadi, .Yod, .Bet, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Pe, .Yod, .Bet, .Shin, .Tav]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 47 ∧ verseTotal .Hebrew v0_216 = 3409 := ⟨rfl, rfl⟩

/-- 2 Samuel 9:13 (Pym 54, 3993). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Pe, .Yod, .Bet, .Shin, .Tav],
    [.Yod, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.He, .Vav, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Pe, .Samekh, .Het],
    [.Shin, .Tav, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 54 ∧ verseTotal .Hebrew v0_217 = 3993 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:1 (Pym 41, 2196). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 41 ∧ verseTotal .Hebrew v0_218 = 2196 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:2 (Pym 93, 3768). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Nun, .Het, .Mem, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 93 ∧ verseTotal .Hebrew v0_219 = 3768 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:3 (Pym 109, 5191). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.He, .Mem, .Kaf, .Bet, .Dalet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .Het, .Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Het, .Qof, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Lamed, .Resh, .Gimel, .Lamed, .He],
    [.Vav, .Lamed, .He, .Pe, .Kaf, .He],
    [.Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 109 ∧ verseTotal .Hebrew v0_220 = 5191 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:4 (Pym 63, 4383). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Gimel, .Lamed, .Het],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Yod],
    [.Zayin, .Qof, .Nun, .MemFinal],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Vav, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Tsadi, .Yod],
    [.Ayin, .Dalet],
    [.Shin, .Tav, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 63 ∧ verseTotal .Hebrew v0_221 = 4383 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:5 (Pym 73, 3963). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Lamed, .Mem, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Het, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .Tsadi, .Mem, .Het],
    [.Zayin, .Qof, .Nun, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 73 ∧ verseTotal .Hebrew v0_222 = 3963 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:6 (Pym 112, 7757). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Alef, .Shin, .Vav],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Resh, .Het, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Tsadi, .Vav, .Bet, .Alef],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tet, .Vav, .Bet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 112 ∧ verseTotal .Hebrew v0_223 = 7757 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:7 (Pym 34, 2029). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 34 ∧ verseTotal .Hebrew v0_224 = 2029 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:8 (Pym 63, 3269). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Alef, .Resh, .MemFinal],
    [.Tsadi, .Vav, .Bet, .Alef],
    [.Vav, .Resh, .Het, .Vav, .Bet],
    [.Vav, .Alef, .Yod, .Shin],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .Ayin, .Kaf, .He],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 63 ∧ verseTotal .Hebrew v0_225 = 3269 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:9 (Pym 70, 3845). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Het, .Vav, .Resh, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 70 ∧ verseTotal .Hebrew v0_226 = 3845 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:10 (Pym 40, 3251). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Bet, .Shin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 40 ∧ verseTotal .Hebrew v0_227 = 3251 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:11 (Pym 63, 3529). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Tav, .Het, .Zayin, .Qof],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Lamed, .KafFinal]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 63 ∧ verseTotal .Hebrew v0_228 = 3529 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:12 (Pym 48, 1979). -/
def v0_229 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof],
    [.Vav, .Nun, .Tav, .Het, .Zayin, .Qof],
    [.Bet, .Ayin, .Dalet],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Ayin, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 48 ∧ verseTotal .Hebrew v0_229 = 1979 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:13 (Pym 38, 1790). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 38 ∧ verseTotal .Hebrew v0_230 = 1790 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:14 (Pym 69, 3077). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Samekh],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Shin, .Yod],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 69 ∧ verseTotal .Hebrew v0_231 = 3077 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:15 (Pym 30, 1517). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .PeFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Yod, .Het, .Dalet]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 30 ∧ verseTotal .Hebrew v0_232 = 1517 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:16 (Pym 62, 4011). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Het, .Yod, .Lamed, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet, .KafFinal],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 62 ∧ verseTotal .Hebrew v0_233 = 4011 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:17 (Pym 69, 3791). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Het, .Lamed, .Alef, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 69 ∧ verseTotal .Hebrew v0_234 = 3791 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:18 (Pym 75, 5878). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Alef, .Resh, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Bet, .KafFinal],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.He, .Kaf, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 75 ∧ verseTotal .Hebrew v0_235 = 5878 := ⟨rfl, rfl⟩

/-- 2 Samuel 10:19 (Pym 84, 4740). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Mem, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 84 ∧ verseTotal .Hebrew v0_236 = 4740 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:1 (Pym 102, 7971). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Tav, .Shin, .Vav, .Bet, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Lamed, .Ayin, .Tav],
    [.Tsadi, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Het, .Tav, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Bet, .He],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 102 ∧ verseTotal .Hebrew v0_237 = 7971 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:2 (Pym 76, 4967). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Shin, .He],
    [.Resh, .Het, .Tsadi, .Tav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Gimel, .Gimel],
    [.Vav, .He, .Alef, .Shin, .He],
    [.Tet, .Vav, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 76 ∧ verseTotal .Hebrew v0_238 = 4967 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:3 (Pym 53, 4604). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Dalet, .Resh, .Shin],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Bet, .Tav],
    [.Alef, .Lamed, .Yod, .Ayin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 53 ∧ verseTotal .Hebrew v0_239 = 4604 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:4 (Pym 62, 4470). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Vav, .Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Tav, .Qof, .Dalet, .Shin, .Tav],
    [.Mem, .Tet, .Mem, .Alef, .Tav, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 62 ∧ verseTotal .Hebrew v0_240 = 4470 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:5 (Pym 33, 3061). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Resh, .He],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 33 ∧ verseTotal .Hebrew v0_241 = 3061 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:6 (Pym 52, 2884). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 52 ∧ verseTotal .Hebrew v0_242 = 2884 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:7 (Pym 51, 2141). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 51 ∧ verseTotal .Hebrew v0_243 = 2141 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:8 (Pym 64, 4190). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Vav, .Resh, .Yod, .He],
    [.Resh, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Resh, .Het, .TsadiFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Mem, .Shin, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 64 ∧ verseTotal .Hebrew v0_244 = 4190 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:9 (Pym 45, 2863). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 45 ∧ verseTotal .Hebrew v0_245 = 2863 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:10 (Pym 73, 3727). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Lamed, .Vav, .Alef],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 73 ∧ verseTotal .Hebrew v0_246 = 3727 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:11 (Pym 133, 7618). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Het, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Tav, .Yod],
    [.Het, .Yod, .KafFinal],
    [.Vav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 133 ∧ verseTotal .Hebrew v0_247 = 7618 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:12 (Pym 65, 3454). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Shin, .Bet],
    [.Bet, .Zayin, .He],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Mem, .Het, .Resh],
    [.Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Mem, .Mem, .Het, .Resh, .Tav]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 65 ∧ verseTotal .Hebrew v0_248 = 3454 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:13 (Pym 72, 3943). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Yod, .Shin, .Kaf, .Resh, .He, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Lamed, .Shin, .Kaf, .Bet],
    [.Bet, .Mem, .Shin, .Kaf, .Bet, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 72 ∧ verseTotal .Hebrew v0_249 = 3943 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:14 (Pym 38, 1769). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Samekh, .Pe, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Vav, .Resh, .Yod, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 38 ∧ verseTotal .Hebrew v0_250 = 1769 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:15 (Pym 60, 3727). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Nun, .Kaf, .He],
    [.Vav, .Mem, .Tav]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 60 ∧ verseTotal .Hebrew v0_251 = 3727 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:16 (Pym 54, 3589). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Mem, .Vav, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Shin, .MemFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 54 ∧ verseTotal .Hebrew v0_252 = 3589 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:17 (Pym 57, 2894). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 57 ∧ verseTotal .Hebrew v0_253 = 2894 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:18 (Pym 31, 1235). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 31 ∧ verseTotal .Hebrew v0_254 = 1235 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:19 (Pym 45, 2533). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 45 ∧ verseTotal .Hebrew v0_255 = 2533 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:20 (Pym 68, 4642). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Lamed, .He],
    [.Het, .Mem, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Gimel, .Shin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 68 ∧ verseTotal .Hebrew v0_256 = 4642 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:21 (Pym 96, 6710). -/
def v0_257 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Bet, .Shin, .Tav],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Shin, .He],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Lamed, .Het],
    [.Resh, .Kaf, .Bet],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Tav, .Bet, .TsadiFinal],
    [.Lamed, .Mem, .He],
    [.Nun, .Gimel, .Shin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Gimel, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Mem, .Tav]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 96 ∧ verseTotal .Hebrew v0_257 = 6710 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:22 (Pym 36, 1563). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 36 ∧ verseTotal .Hebrew v0_258 = 1563 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:23 (Pym 65, 3103). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Nun, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Pe, .Tav, .Het],
    [.He, .Shin, .Ayin, .Resh]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 65 ∧ verseTotal .Hebrew v0_259 = 3103 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:24 (Pym 59, 2775). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Mem, .Vav, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Yod, .Mem, .Vav, .Tav, .Vav],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Mem, .Tav]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 59 ∧ verseTotal .Hebrew v0_260 = 2775 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:25 (Pym 91, 4364). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Kaf, .Zayin, .He],
    [.Vav, .Kaf, .Zayin, .He],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.He, .Het, .Resh, .Bet],
    [.He, .Het, .Zayin, .Qof],
    [.Mem, .Lamed, .Het, .Mem, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Resh, .Samekh, .He],
    [.Vav, .Het, .Zayin, .Qof, .He, .Vav]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 91 ∧ verseTotal .Hebrew v0_261 = 4364 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:26 (Pym 37, 3504). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Shin, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Alef, .Yod, .Shin, .He],
    [.Vav, .Tav, .Samekh, .Pe, .Dalet],
    [.Ayin, .Lamed],
    [.Bet, .Ayin, .Lamed, .He]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 37 ∧ verseTotal .Hebrew v0_262 = 3504 := ⟨rfl, rfl⟩

/-- 2 Samuel 11:27 (Pym 73, 4181). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Alef, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Resh, .Ayin],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 73 ∧ verseTotal .Hebrew v0_263 = 4181 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:1 (Pym 66, 4271). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Alef, .Het, .Tav],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Alef, .Het, .Dalet],
    [.Resh, .Alef, .Shin]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 66 ∧ verseTotal .Hebrew v0_264 = 4271 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:2 (Pym 22, 1336). -/
def v0_265 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Yod, .Resh],
    [.He, .Yod, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 22 ∧ verseTotal .Hebrew v0_265 = 1336 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:3 (Pym 90, 7031). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Bet, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Qof, .Tet, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .He],
    [.Vav, .Yod, .Het, .Yod, .He],
    [.Vav, .Tav, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Pe, .Tav, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Kaf, .Samekh, .Vav],
    [.Tav, .Shin, .Tav, .He],
    [.Vav, .Bet, .Het, .Yod, .Qof, .Vav],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Kaf, .Bet, .Tav]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 90 ∧ verseTotal .Hebrew v0_266 = 7031 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:4 (Pym 84, 6118). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh],
    [.Vav, .Yod, .Het, .Mem, .Lamed],
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Vav, .Mem, .Bet, .Qof, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Alef, .Resh, .Het],
    [.He, .Bet, .Alef],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Shin, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 84 ∧ verseTotal .Hebrew v0_267 = 6118 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:5 (Pym 50, 3141). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Alef, .Yod, .Shin],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Ayin, .Shin, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 50 ∧ verseTotal .Hebrew v0_268 = 3141 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:6 (Pym 48, 4235). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Bet, .Shin, .He],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Het, .Mem, .Lamed]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 48 ∧ verseTotal .Hebrew v0_269 = 4235 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:7 (Pym 77, 5056). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Shin, .Het, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Tsadi, .Lamed, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 77 ∧ verseTotal .Hebrew v0_270 = 5056 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:8 (Pym 78, 4838). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Bet, .Het, .Yod, .Qof, .KafFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Alef, .Samekh, .Pe, .He],
    [.Lamed, .KafFinal],
    [.Kaf, .He, .Nun, .He],
    [.Vav, .Kaf, .He, .Nun, .He]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 78 ∧ verseTotal .Hebrew v0_271 = 4838 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:9 (Pym 85, 7583). -/
def v0_272 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Zayin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.He, .Kaf, .Yod, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Alef, .Tav, .Vav],
    [.He, .Resh, .Gimel, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 85 ∧ verseTotal .Hebrew v0_272 = 7583 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:10 (Pym 63, 5849). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Het, .Resh, .Bet],
    [.Mem, .Bet, .Yod, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Zayin, .Tav, .Nun, .Yod],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 63 ∧ verseTotal .Hebrew v0_273 = 5849 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:11 (Pym 80, 6241). -/
def v0_274 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin, .He],
    [.Mem, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Shin, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Resh, .Ayin, .Yod, .KafFinal],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Nun, .Shin, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Shin, .Mem, .Shin],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 80 ∧ verseTotal .Hebrew v0_274 = 6241 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:12 (Pym 48, 4306). -/
def v0_275 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 48 ∧ verseTotal .Hebrew v0_275 = 4306 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:13 (Pym 58, 3759). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Gimel, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Het, .Tet, .Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 58 ∧ verseTotal .Hebrew v0_276 = 3759 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:14 (Pym 48, 2635). -/
def v0_277 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Yod],
    [.Nun, .Alef, .TsadiFinal],
    [.Nun, .Alef, .Tsadi, .Tav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Gimel, .MemFinal],
    [.He, .Bet, .NunFinal],
    [.He, .Yod, .Lamed, .Vav, .Dalet],
    [.Lamed, .KafFinal],
    [.Mem, .Vav, .Tav],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 48 ∧ verseTotal .Hebrew v0_277 = 2635 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:15 (Pym 51, 3474). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Shin, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Nun, .Shin]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 51 ∧ verseTotal .Hebrew v0_278 = 3474 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:16 (Pym 47, 2340). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Ayin, .Dalet],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Tsadi, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .Bet, .Alef],
    [.Vav, .Lamed, .NunFinal],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 47 ∧ verseTotal .Hebrew v0_279 = 2340 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:17 (Pym 47, 2244). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .He, .Qof, .Yod, .Mem, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 47 ∧ verseTotal .Hebrew v0_280 = 2244 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:18 (Pym 115, 5218). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Nun, .He],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Het, .Yod],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Ayin, .Shin, .He],
    [.Resh, .Ayin, .He]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 115 ∧ verseTotal .Hebrew v0_281 = 5218 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:19 (Pym 66, 3373). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Mem, .Tav, .Lamed, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Tav]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 66 ∧ verseTotal .Hebrew v0_282 = 3373 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:20 (Pym 79, 4381). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Resh, .Het, .TsadiFinal],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Vav, .Yod, .Het, .Lamed, .PeFinal],
    [.Shin, .Mem, .Lamed, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 79 ∧ verseTotal .Hebrew v0_283 = 4381 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:21 (Pym 72, 5357). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Yod, .Lamed, .Dalet],
    [.Het, .Yod],
    [.Tsadi, .Mem, .Tav],
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Qof, .Mem, .Tav],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 72 ∧ verseTotal .Hebrew v0_284 = 5357 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:22 (Pym 53, 2028). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.He, .Yod, .Lamed, .Dalet],
    [.Het, .Yod],
    [.Tsadi, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Bet, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Yod, .Het, .Nun, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.He, .Yod, .Lamed, .Dalet]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 53 ∧ verseTotal .Hebrew v0_285 = 2028 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:23 (Pym 53, 2265). -/
def v0_286 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Mem, .Tav],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Nun, .Yod],
    [.Tsadi, .MemFinal],
    [.He, .Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Shin, .Yod, .Bet, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Nun, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 53 ∧ verseTotal .Hebrew v0_286 = 2265 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:24 (Pym 64, 4505). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .He, .Bet, .Vav]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 64 ∧ verseTotal .Hebrew v0_287 = 4505 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:25 (Pym 41, 2351). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Dalet, .Yod, .Dalet, .Yod, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 41 ∧ verseTotal .Hebrew v0_288 = 2351 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:26 (Pym 36, 1802). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 36 ∧ verseTotal .Hebrew v0_289 = 1802 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:27 (Pym 51, 2846). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Vav, .Alef, .Bet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Het, .Mem, .Tav, .Yod],
    [.Bet, .Resh, .Bet, .He],
    [.Gimel, .MemFinal],
    [.Lamed, .Kaf, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Resh],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 51 ∧ verseTotal .Hebrew v0_290 = 2846 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:28 (Pym 57, 4021). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Het, .Nun, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Lamed, .Kaf, .Dalet, .He],
    [.Pe, .NunFinal],
    [.Alef, .Lamed, .Kaf, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 57 ∧ verseTotal .Hebrew v0_291 = 4021 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:29 (Pym 36, 1586). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Resh, .Bet, .Tav, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 36 ∧ verseTotal .Hebrew v0_292 = 1586 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:30 (Pym 73, 5146). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Mem, .Shin, .Qof, .Lamed, .He],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 73 ∧ verseTotal .Hebrew v0_293 = 5146 := ⟨rfl, rfl⟩

/-- 2 Samuel 12:31 (Pym 102, 6230). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Bet, .Mem, .Gimel, .Resh, .He],
    [.Vav, .Bet, .Het, .Resh, .Tsadi, .Yod],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Bet, .Mem, .Gimel, .Zayin, .Resh, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .NunFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 102 ∧ verseTotal .Hebrew v0_294 = 6230 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:1 (Pym 53, 2544). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Het, .Vav, .Tav],
    [.Yod, .Pe, .He],
    [.Vav, .Shin, .Mem, .He],
    [.Tav, .Mem, .Resh],
    [.Vav, .Yod, .Alef, .He, .Bet, .He],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 53 ∧ verseTotal .Hebrew v0_295 = 2544 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:2 (Pym 66, 4535). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Lamed, .Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .He, .Tav, .Het, .Lamed, .Vav, .Tav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Yod, .Pe, .Lamed, .Alef],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He],
    [.Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 66 ∧ verseTotal .Hebrew v0_296 = 4535 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:3 (Pym 45, 1879). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Resh, .Ayin],
    [.Vav, .Shin, .Mem, .Vav],
    [.Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Het, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 45 ∧ verseTotal .Hebrew v0_297 = 1879 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:4 (Pym 78, 4509). -/
def v0_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .He],
    [.Kaf, .Kaf, .He],
    [.Dalet, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .MemFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .He, .Bet]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 78 ∧ verseTotal .Hebrew v0_298 = 4509 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:5 (Pym 110, 8279). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Vav, .He, .Tav, .Het, .Lamed],
    [.Vav, .Bet, .Alef],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Tav, .Bet, .Alef],
    [.Nun, .Alef],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Bet, .Resh, .Nun, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Alef, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Mem, .Yod, .Dalet, .He]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 110 ∧ verseTotal .Hebrew v0_299 = 8279 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:6 (Pym 84, 5772). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Vav, .Yod, .Tav, .Het, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Nun, .Alef],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Yod],
    [.Vav, .Tav, .Lamed, .Bet, .Bet],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Tav, .Yod],
    [.Lamed, .Bet, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Bet, .Resh, .He],
    [.Mem, .Yod, .Dalet, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 84 ∧ verseTotal .Hebrew v0_300 = 5772 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:7 (Pym 50, 3085). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Yod],
    [.Nun, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod],
    [.Lamed, .Vav],
    [.He, .Bet, .Resh, .Yod, .He]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 50 ∧ verseTotal .Hebrew v0_301 = 3085 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:8 (Pym 65, 6073). -/
def v0_302 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Tav, .Mem, .Resh],
    [.Bet, .Yod, .Tav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .Kaf, .Bet],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Bet, .Tsadi, .Qof],
    [.Vav, .Tav, .Lamed, .Vav, .Shin],
    [.Vav, .Tav, .Lamed, .Bet, .Bet],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Bet, .Shin, .Lamed],
    [.Alef, .Tav],
    [.He, .Lamed, .Bet, .Bet, .Vav, .Tav]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 65 ∧ verseTotal .Hebrew v0_302 = 6073 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:9 (Pym 70, 4489). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Resh, .Tav],
    [.Vav, .Tav, .Tsadi, .Qof],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Lamed, .Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 70 ∧ verseTotal .Hebrew v0_303 = 4489 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:10 (Pym 79, 5938). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh],
    [.He, .Bet, .Yod, .Alef, .Yod],
    [.He, .Bet, .Resh, .Yod, .He],
    [.He, .Het, .Dalet, .Resh],
    [.Vav, .Alef, .Bet, .Resh, .He],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Vav, .Tav, .Qof, .Het],
    [.Tav, .Mem, .Resh],
    [.Alef, .Tav],
    [.He, .Lamed, .Bet, .Bet, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Lamed, .Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .He],
    [.He, .Het, .Dalet, .Resh, .He]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 79 ∧ verseTotal .Hebrew v0_304 = 5938 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:11 (Pym 42, 2163). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Bet, .Vav, .Alef, .Yod],
    [.Shin, .Kaf, .Bet, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Het, .Vav, .Tav, .Yod]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 42 ∧ verseTotal .Hebrew v0_305 = 2163 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:12 (Pym 52, 4115). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Nun, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Nun, .Bet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 52 ∧ verseTotal .Hebrew v0_306 = 4115 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:13 (Pym 71, 4089). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Nun, .He],
    [.Alef, .Vav, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Het, .Resh, .Pe, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Kaf, .Alef, .Het, .Dalet],
    [.He, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Tav, .He],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 71 ∧ verseTotal .Hebrew v0_307 = 4089 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:14 (Pym 37, 1779). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Yod, .Ayin, .Nun, .He],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Tav, .He]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 37 ∧ verseTotal .Hebrew v0_308 = 1779 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:15 (Pym 73, 3486). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Nun, .Alef, .He],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Shin, .Nun, .Alef, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Shin, .Nun, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef, .He],
    [.Mem, .Alef, .He, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Qof, .Vav, .Mem, .Yod],
    [.Lamed, .Kaf, .Yod]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 73 ∧ verseTotal .Hebrew v0_309 = 3486 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:16 (Pym 60, 4869). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Vav, .Dalet, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .Alef, .Het, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Shin, .Lamed, .Het, .Nun, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Lamed, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 60 ∧ verseTotal .Hebrew v0_310 = 4869 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:17 (Pym 54, 4534). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Nun, .Ayin, .Lamed],
    [.He, .Dalet, .Lamed, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 54 ∧ verseTotal .Hebrew v0_311 = 4534 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:18 (Pym 72, 6052). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Tav, .Nun, .Tav],
    [.Pe, .Samekh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tav, .Lamed, .Bet, .Shin, .NunFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Mem, .Ayin, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Vav, .Tav, .He],
    [.Mem, .Shin, .Resh, .Tav, .Vav],
    [.He, .Het, .Vav, .TsadiFinal],
    [.Vav, .Nun, .Ayin, .Lamed],
    [.He, .Dalet, .Lamed, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 72 ∧ verseTotal .Hebrew v0_312 = 6052 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:19 (Pym 63, 6179). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Tav, .Mem, .Resh],
    [.Alef, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .He],
    [.Vav, .Kaf, .Tav, .Nun, .Tav],
    [.He, .Pe, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Qof, .Resh, .Ayin, .He],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Yod, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Zayin, .Ayin, .Qof, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 63 ∧ verseTotal .Hebrew v0_313 = 6179 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:20 (Pym 102, 6958). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .He],
    [.He, .Alef, .Mem, .Yod, .Nun, .Vav, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Het, .Vav, .Tav, .Yod],
    [.He, .Het, .Resh, .Yod, .Shin, .Yod],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Tav, .Shin, .Bet],
    [.Tav, .Mem, .Resh],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .He]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 102 ∧ verseTotal .Hebrew v0_314 = 6958 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:21 (Pym 34, 1583). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 34 ∧ verseTotal .Hebrew v0_315 = 1583 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:22 (Pym 67, 5012). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .Mem, .Resh, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Vav]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 67 ∧ verseTotal .Hebrew v0_316 = 5012 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:23 (Pym 70, 3757). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Gimel, .Zayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 70 ∧ verseTotal .Hebrew v0_317 = 3757 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:24 (Pym 57, 1595). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Gimel, .Zayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Nun, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 57 ∧ verseTotal .Hebrew v0_318 = 1595 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:25 (Pym 68, 2554). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Nun, .Lamed, .KafFinal],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 68 ∧ verseTotal .Hebrew v0_319 = 2554 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:26 (Pym 51, 2060). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .KafFinal],
    [.Nun, .Alef],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Lamed, .KafFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 51 ∧ verseTotal .Hebrew v0_320 = 2060 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:27 (Pym 40, 2696). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .Vav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 40 ∧ verseTotal .Hebrew v0_321 = 2696 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:28 (Pym 111, 6346). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Vav],
    [.Nun, .Alef],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Lamed, .Bet],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Vav, .He, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 111 ∧ verseTotal .Hebrew v0_322 = 6346 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:29 (Pym 68, 3725). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Dalet, .Vav],
    [.Vav, .Yod, .Nun, .Samekh, .Vav]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 68 ∧ verseTotal .Hebrew v0_323 = 3725 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:30 (Pym 62, 2865). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .He],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Shin, .Mem, .Ayin, .He],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .He],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Mem, .He, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 62 ∧ verseTotal .Hebrew v0_324 = 2865 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:31 (Pym 51, 2476). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Qof, .Resh, .Ayin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 51 ∧ verseTotal .Hebrew v0_325 = 2476 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:32 (Pym 108, 6863). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Het, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Yod, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Mem, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Shin, .Vav, .Mem, .He],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .Tav, .Vav],
    [.Alef, .Tav],
    [.Tav, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Vav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 108 ∧ verseTotal .Hebrew v0_326 = 6863 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:33 (Pym 56, 2921). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Mem, .Tav]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 56 ∧ verseTotal .Hebrew v0_327 = 2921 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:34 (Pym 61, 3497). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Tsadi, .Pe, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Mem, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Mem, .Tsadi, .Dalet],
    [.He, .He, .Resh]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 61 ∧ verseTotal .Hebrew v0_328 = 3497 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:35 (Pym 42, 1093). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .NunFinal],
    [.He, .Yod, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 42 ∧ verseTotal .Hebrew v0_329 = 1093 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:36 (Pym 69, 1958). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Kaf, .Vav],
    [.Bet, .Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 69 ∧ verseTotal .Hebrew v0_330 = 1958 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:37 (Pym 53, 2919). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Resh, .Het],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod, .Het, .Vav, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .Tav, .Alef, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 53 ∧ verseTotal .Hebrew v0_331 = 2919 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:38 (Pym 31, 2571). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Resh, .Het],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .Shin, .Vav, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 31 ∧ verseTotal .Hebrew v0_332 = 2571 := ⟨rfl, rfl⟩

/-- 2 Samuel 13:39 (Pym 39, 2341). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Mem, .Nun, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Tav]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 39 ∧ verseTotal .Hebrew v0_333 = 2341 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:1 (Pym 30, 1102). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Yod, .He],
    [.Kaf, .Yod],
    [.Lamed, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 30 ∧ verseTotal .Hebrew v0_334 = 1102 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:2 (Pym 99, 6547). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Vav, .Alef, .Bet],
    [.Tav, .Qof, .Vav, .Ayin, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Tav, .Alef, .Bet, .Lamed, .Yod],
    [.Nun, .Alef],
    [.Vav, .Lamed, .Bet, .Shin, .Yod],
    [.Nun, .Alef],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Samekh, .Vav, .Kaf, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Kaf, .Alef, .Shin, .He],
    [.Zayin, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Tav, .Alef, .Bet, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Tav]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 99 ∧ verseTotal .Hebrew v0_335 = 6547 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:3 (Pym 46, 2571). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Pe, .Yod, .He]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 46 ∧ verseTotal .Hebrew v0_336 = 2571 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:4 (Pym 55, 5325). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Tav, .Qof, .Ayin, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod, .He],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Vav, .Shin, .Ayin, .He],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 55 ∧ verseTotal .Hebrew v0_337 = 5325 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:5 (Pym 42, 2432). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Lamed],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Yod, .Shin, .Yod]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 42 ∧ verseTotal .Hebrew v0_338 = 2432 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:6 (Pym 63, 3880). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Tsadi, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed],
    [.Bet, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 63 ∧ verseTotal .Hebrew v0_339 = 3880 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:7 (Pym 126, 10538). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Qof, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Het, .He],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Nun, .Yod],
    [.Alef, .Tav],
    [.Mem, .Kaf, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Nun, .Mem, .Tav, .He, .Vav],
    [.Bet, .Nun, .Pe, .Shin],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel],
    [.Vav, .Nun, .Shin, .Mem, .Yod, .Dalet, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .Resh, .Shin],
    [.Vav, .Kaf, .Bet, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Het, .Lamed, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Vav, .MemFinal],
    [.Lamed, .Alef, .Yod, .Shin, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 126 ∧ verseTotal .Hebrew v0_340 = 10538 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:8 (Pym 35, 1515). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Kaf, .Yod],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tsadi, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 35 ∧ verseTotal .Hebrew v0_341 = 1515 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:9 (Pym 59, 3361). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Tav, .Qof, .Vav, .Ayin, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Samekh, .Alef, .Vav],
    [.Nun, .Qof, .Yod]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 59 ∧ verseTotal .Hebrew v0_342 = 3361 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:10 (Pym 43, 1927). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Gimel, .Ayin, .Tav],
    [.Bet, .KafFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 43 ∧ verseTotal .Hebrew v0_343 = 1927 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:11 (Pym 84, 5711). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Yod, .Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .He, .Resh, .Bet, .Yod, .Tav],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Lamed, .Shin, .Het, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Shin, .Ayin, .Resh, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 84 ∧ verseTotal .Hebrew v0_344 = 5711 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:12 (Pym 42, 3293). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh, .Yod]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 42 ∧ verseTotal .Hebrew v0_345 = 3293 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:13 (Pym 70, 4767). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Lamed, .Mem, .He],
    [.Het, .Shin, .Bet, .Tav, .He],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .Alef, .Shin, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Yod, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Het, .Vav]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 70 ∧ verseTotal .Hebrew v0_346 = 4767 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:14 (Pym 73, 5009). -/
def v0_347 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Nun, .Mem, .Vav, .Tav],
    [.Vav, .Kaf, .Mem, .Yod, .MemFinal],
    [.He, .Nun, .Gimel, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Vav, .Het, .Shin, .Bet],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Yod, .Dalet, .Het],
    [.Mem, .Mem, .Nun, .Vav],
    [.Nun, .Dalet, .Het]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 73 ∧ verseTotal .Hebrew v0_347 = 5009 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:15 (Pym 88, 6292). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Mem, .Tav, .Vav]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 88 ∧ verseTotal .Hebrew v0_348 = 6292 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:16 (Pym 56, 3919). -/
def v0_349 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .Vav],
    [.Mem, .Kaf, .PeFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Het, .Dalet],
    [.Mem, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 56 ∧ verseTotal .Hebrew v0_349 = 3919 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:17 (Pym 84, 3499). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Nun, .Vav, .Het, .He],
    [.Kaf, .Yod],
    [.Kaf, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .He, .Resh, .Ayin],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Yod, .He, .Yod],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 84 ∧ verseTotal .Hebrew v0_350 = 3499 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:18 (Pym 71, 4419). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Kaf, .Het, .Dalet, .Yod],
    [.Mem, .Mem, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 71 ∧ verseTotal .Hebrew v0_351 = 4419 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:19 (Pym 130, 7562). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Dalet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Shin],
    [.Lamed, .He, .Mem, .Yod, .NunFinal],
    [.Vav, .Lamed, .He, .Shin, .Mem, .Yod, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Vav, .Alef],
    [.Tsadi, .Vav, .Nun, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Shin, .MemFinal],
    [.Bet, .Pe, .Yod],
    [.Shin, .Pe, .Het, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 130 ∧ verseTotal .Hebrew v0_352 = 7562 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:20 (Pym 76, 4803). -/
def v0_353 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Samekh, .Bet, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Het, .Kaf, .MemFinal],
    [.Kaf, .Het, .Kaf, .Mem, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 76 ∧ verseTotal .Hebrew v0_353 = 4803 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:21 (Pym 54, 3801). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .KafFinal],
    [.He, .Shin, .Bet],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 54 ∧ verseTotal .Hebrew v0_354 = 3801 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:22 (Pym 97, 5210). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 97 ∧ verseTotal .Hebrew v0_355 = 5210 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:23 (Pym 35, 2140). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .Shin, .Vav, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 35 ∧ verseTotal .Hebrew v0_356 = 2140 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:24 (Pym 57, 2650). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Samekh, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Pe, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 57 ∧ verseTotal .Hebrew v0_357 = 2650 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:25 (Pym 59, 2413). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Yod, .Pe, .He],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Lamed, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Dalet, .Qof, .Dalet, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 59 ∧ verseTotal .Hebrew v0_358 = 2413 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:26 (Pym 80, 5261). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Qof, .TsadiFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Lamed, .Het],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Gimel, .Lamed, .Het, .Vav],
    [.Vav, .Shin, .Qof, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Resh, .Alef, .Shin, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 80 ∧ verseTotal .Hebrew v0_359 = 5261 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:27 (Pym 52, 4500). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav],
    [.Alef, .Het, .Tav],
    [.Vav, .Shin, .Mem, .He],
    [.Tav, .Mem, .Resh],
    [.He, .Yod, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Shin, .He],
    [.Yod, .Pe, .Tav],
    [.Mem, .Resh, .Alef, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 52 ∧ verseTotal .Hebrew v0_360 = 4500 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:28 (Pym 39, 2663). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .He]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 39 ∧ verseTotal .Hebrew v0_361 = 2663 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:29 (Pym 66, 3093). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Bet, .Vav, .Alef]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 66 ∧ verseTotal .Hebrew v0_362 = 3093 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:30 (Pym 76, 4911). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Resh, .Alef, .Vav],
    [.Het, .Lamed, .Qof, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .He, .Vav, .Tsadi, .Tav, .Yod, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Tsadi, .Tav, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Qof, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 76 ∧ verseTotal .Hebrew v0_363 = 4911 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:31 (Pym 61, 3405). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.He, .Tsadi, .Yod, .Tav, .Vav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Qof, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 61 ∧ verseTotal .Hebrew v0_364 = 3405 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:32 (Pym 112, 6555). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Nun, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.He, .Nun, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.Mem, .Gimel, .Shin, .Vav, .Resh],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Resh, .Alef, .He],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Shin],
    [.Bet, .Yod],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Mem, .Tav, .Nun, .Yod]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 112 ∧ verseTotal .Hebrew v0_365 = 6555 := ⟨rfl, rfl⟩

/-- 2 Samuel 14:33 (Pym 84, 3539). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Qof],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 84 ∧ verseTotal .Hebrew v0_366 = 3539 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:1 (Pym 51, 2835). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Resh, .Kaf, .Bet, .He],
    [.Vav, .Samekh, .Samekh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 51 ∧ verseTotal .Hebrew v0_367 = 2835 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:2 (Pym 117, 6610). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Kaf, .Yod, .MemFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Resh, .Yod, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Alef, .Het, .Dalet],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 117 ∧ verseTotal .Hebrew v0_368 = 6610 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:3 (Pym 49, 2379). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Resh, .Alef, .He],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Nun, .Kaf, .Het, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 49 ∧ verseTotal .Hebrew v0_369 = 2379 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:4 (Pym 63, 4109). -/
def v0_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Mem, .Nun, .Yod],
    [.Shin, .Pe, .Tet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Resh, .Yod, .Bet],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .He, .Tsadi, .Dalet, .Qof, .Tav, .Yod, .Vav]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 63 ∧ verseTotal .Hebrew v0_370 = 4109 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:5 (Pym 43, 3255). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Yod, .Shin],
    [.Lamed, .He, .Shin, .Tav, .Het, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof],
    [.Lamed, .Vav],
    [.Vav, .Nun, .Shin, .Qof],
    [.Lamed, .Vav]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 43 ∧ verseTotal .Hebrew v0_371 = 3255 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:6 (Pym 67, 4519). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Gimel, .Nun, .Bet],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 67 ∧ verseTotal .Hebrew v0_372 = 4519 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:7 (Pym 69, 4339). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 69 ∧ verseTotal .Hebrew v0_373 = 4339 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:8 (Pym 64, 4649). -/
def v0_374 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Gimel, .Shin, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 64 ∧ verseTotal .Hebrew v0_374 = 4649 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:9 (Pym 32, 1309). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 32 ∧ verseTotal .Hebrew v0_375 = 1309 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:10 (Pym 69, 5277). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Shin, .Mem, .Ayin, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Pe, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 69 ∧ verseTotal .Hebrew v0_376 = 5277 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:11 (Pym 55, 3630). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Lamed, .Kaf, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Tav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 55 ∧ verseTotal .Hebrew v0_377 = 3630 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:12 (Pym 84, 4800). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.He, .Gimel, .Yod, .Lamed, .Nun, .Yod],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Dalet, .Vav, .Dalet],
    [.Mem, .Ayin, .Yod, .Resh, .Vav],
    [.Mem, .Gimel, .Lamed, .He],
    [.Bet, .Zayin, .Bet, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Qof, .Shin, .Resh],
    [.Alef, .Mem, .TsadiFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Resh, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 84 ∧ verseTotal .Hebrew v0_378 = 4800 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:13 (Pym 41, 1899). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Gimel, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Bet],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 41 ∧ verseTotal .Hebrew v0_379 = 1899 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:14 (Pym 115, 6639). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Vav, .Mem, .Vav],
    [.Vav, .Nun, .Bet, .Resh, .Het, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Mem, .He, .Resh, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Pe, .NunFinal],
    [.Yod, .Mem, .He, .Resh],
    [.Vav, .He, .Shin, .Gimel, .Nun, .Vav],
    [.Vav, .He, .Dalet, .Yod, .Het],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .He, .Kaf, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 115 ∧ verseTotal .Hebrew v0_380 = 6639 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:15 (Pym 46, 1687). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 46 ∧ verseTotal .Hebrew v0_381 = 1687 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:16 (Pym 53, 3938). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Pe, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 53 ∧ verseTotal .Hebrew v0_382 = 3938 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:17 (Pym 34, 1525). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Resh, .Het, .Qof]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 34 ∧ verseTotal .Hebrew v0_383 = 1525 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:18 (Pym 79, 5585). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Tav, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Bet, .Resh, .Gimel, .Lamed, .Vav],
    [.Mem, .Gimel, .Tav],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 79 ∧ verseTotal .Hebrew v0_384 = 5585 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:19 (Pym 69, 4909). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Tav, .Yod],
    [.He, .Gimel, .Tav, .Yod],
    [.Lamed, .Mem, .He],
    [.Tav, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Shin, .Vav, .Bet],
    [.Vav, .Shin, .Bet],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Gimel, .Lamed, .He],
    [.Alef, .Tav, .He],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .KafFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 69 ∧ verseTotal .Hebrew v0_385 = 4909 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:20 (Pym 69, 3926). -/
def v0_386 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Vav, .Lamed],
    [.Bet, .Vav, .Alef, .KafFinal],
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.Alef, .Nun, .Vav, .Ayin, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Shin, .Vav, .Bet],
    [.Vav, .He, .Shin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 69 ∧ verseTotal .Hebrew v0_386 = 3926 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:21 (Pym 86, 3970). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Het, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 86 ∧ verseTotal .Hebrew v0_387 = 3970 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:22 (Pym 51, 3639). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Tav, .Yod],
    [.He, .Gimel, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Tet, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 51 ∧ verseTotal .Hebrew v0_388 = 3639 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:23 (Pym 73, 3534). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Vav, .Kaf, .Yod, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Bet, .Resh],
    [.Bet, .Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 73 ∧ verseTotal .Hebrew v0_389 = 3534 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:24 (Pym 88, 5677). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Gimel, .MemFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Qof, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 88 ∧ verseTotal .Hebrew v0_390 = 5677 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:25 (Pym 72, 3848). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Shin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Nun, .Yod],
    [.Vav, .He, .Resh, .Alef, .Nun, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Vav, .He, .Vav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 72 ∧ verseTotal .Hebrew v0_391 = 3848 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:26 (Pym 41, 2190). -/
def v0_392 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Kaf, .He],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Bet, .KafFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 41 ∧ verseTotal .Hebrew v0_392 = 2190 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:27 (Pym 75, 4688). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Resh, .Vav, .Alef, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Bet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 75 ∧ verseTotal .Hebrew v0_393 = 4688 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:28 (Pym 44, 2340). -/
def v0_394 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav, .Mem, .He, .Mem, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .Mem, .Kaf, .MemFinal],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 44 ∧ verseTotal .Hebrew v0_394 = 2340 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:29 (Pym 39, 3136). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 39 ∧ verseTotal .Hebrew v0_395 = 3136 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:30 (Pym 79, 3947). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .He],
    [.He, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .Bet, .Vav, .Kaf, .He],
    [.Vav, .Resh, .Alef, .Shin],
    [.Lamed, .Vav],
    [.Het, .Pe, .Vav, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Yod, .Het, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Het, .Pe, .Vav],
    [.Alef, .Yod, .Shin],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .He],
    [.Vav, .Bet, .Kaf, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 79 ∧ verseTotal .Hebrew v0_396 = 3947 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:31 (Pym 60, 3931). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Dalet],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Bet, .Qof, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Samekh, .Kaf, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 60 ∧ verseTotal .Hebrew v0_397 = 3931 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:32 (Pym 71, 5592). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Bet, .Alef],
    [.Ayin, .Dalet],
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Tav, .Het, .Vav, .He],
    [.Shin, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Het, .Vav, .Shin, .Yod],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Ayin],
    [.Kaf, .Tav, .Nun, .Tav, .Vav],
    [.Vav, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 71 ∧ verseTotal .Hebrew v0_398 = 5592 := ⟨rfl, rfl⟩

/-- 2 Samuel 15:33 (Pym 30, 2333). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .MemFinal],
    [.Ayin, .Bet, .Resh, .Tav],
    [.Alef, .Tav, .Yod],
    [.Vav, .He, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Alef]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 30 ∧ verseTotal .Hebrew v0_399 = 2333 := ⟨rfl, rfl⟩
