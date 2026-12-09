/-!
# The Tapestry — Tanakh 10-1Kgs, part 1 of 3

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


/-- 1 Kings 1:1 (Pym 38, 676). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .He, .Vav],
    [.Bet, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 38 ∧ verseTotal .Hebrew v0_0 = 676 := ⟨rfl, rfl⟩

/-- 1 Kings 1:2 (Pym 81, 3861). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Ayin, .Resh, .He],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Vav, .Ayin, .Mem, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Samekh, .Kaf, .Nun, .Tav],
    [.Vav, .Shin, .Kaf, .Bet, .He],
    [.Bet, .Het, .Yod, .Qof, .KafFinal],
    [.Vav, .Het, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 81 ∧ verseTotal .Hebrew v0_1 = 3861 := ⟨rfl, rfl⟩

/-- 1 Kings 1:3 (Pym 57, 3710). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Nun, .Ayin, .Resh, .He],
    [.Yod, .Pe, .He],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Gimel],
    [.He, .Shin, .Vav, .Nun, .Mem, .Yod, .Tav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Tav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 57 ∧ verseTotal .Hebrew v0_2 = 3710 := ⟨rfl, rfl⟩

/-- 1 Kings 1:4 (Pym 44, 3159). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh, .He],
    [.Yod, .Pe, .He],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Samekh, .Kaf, .Nun, .Tav],
    [.Vav, .Tav, .Shin, .Resh, .Tav, .He, .Vav],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 44 ∧ verseTotal .Hebrew v0_3 = 3159 := ⟨rfl, rfl⟩

/-- 1 Kings 1:5 (Pym 61, 4274). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Gimel, .Yod, .Tav],
    [.Mem, .Tav, .Nun, .Shin, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 61 ∧ verseTotal .Hebrew v0_4 = 4274 := ⟨rfl, rfl⟩

/-- 1 Kings 1:6 (Pym 64, 3330). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Tsadi, .Bet, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Kaf, .Kaf, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Tet, .Vav, .Bet],
    [.Tav, .Alef, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Tav, .Vav],
    [.Yod, .Lamed, .Dalet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 64 ∧ verseTotal .Hebrew v0_5 = 3330 := ⟨rfl, rfl⟩

/-- 1 Kings 1:7 (Pym 50, 2148). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 50 ∧ verseTotal .Hebrew v0_6 = 2148 := ⟨rfl, rfl⟩

/-- 1 Kings 1:8 (Pym 69, 2863). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Resh, .Ayin, .Yod],
    [.Vav, .He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 69 ∧ verseTotal .Hebrew v0_7 = 2863 := ⟨rfl, rfl⟩

/-- 1 Kings 1:9 (Pym 86, 4021). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Mem, .Resh, .Yod, .Alef],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.He, .Zayin, .Het, .Lamed, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 86 ∧ verseTotal .Hebrew v0_8 = 4021 := ⟨rfl, rfl⟩

/-- 1 Kings 1:10 (Pym 43, 2866). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 43 ∧ verseTotal .Hebrew v0_9 = 2866 := ⟨rfl, rfl⟩

/-- 1 Kings 1:11 (Pym 65, 4026). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Het, .Gimel, .Yod, .Tav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 65 ∧ verseTotal .Hebrew v0_10 = 4026 := ⟨rfl, rfl⟩

/-- 1 Kings 1:12 (Pym 41, 3178). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Yod],
    [.Alef, .Yod, .Ayin, .Tsadi, .KafFinal],
    [.Nun, .Alef],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Mem, .Lamed, .Tet, .Yod],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.Bet, .Nun, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 41 ∧ verseTotal .Hebrew v0_11 = 3178 := ⟨rfl, rfl⟩

/-- 1 Kings 1:13 (Pym 97, 4708). -/
def v0_12 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Yod],
    [.Vav, .Bet, .Alef, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .KafFinal],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 97 ∧ verseTotal .Hebrew v0_12 = 4708 := ⟨rfl, rfl⟩

/-- 1 Kings 1:14 (Pym 46, 2791). -/
def v0_13 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Vav, .Dalet, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh, .Tav],
    [.Shin, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 46 ∧ verseTotal .Hebrew v0_13 = 2791 := ⟨rfl, rfl⟩

/-- 1 Kings 1:15 (Pym 54, 4403). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Het, .Dalet, .Resh, .He],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Zayin, .Qof, .NunFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Bet, .Yod, .Shin, .Gimel],
    [.He, .Shin, .Vav, .Nun, .Mem, .Yod, .Tav],
    [.Mem, .Shin, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 54 ∧ verseTotal .Hebrew v0_14 = 4403 := ⟨rfl, rfl⟩

/-- 1 Kings 1:16 (Pym 32, 2971). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Dalet],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 32 ∧ verseTotal .Hebrew v0_15 = 2971 := ⟨rfl, rfl⟩

/-- 1 Kings 1:17 (Pym 64, 3878). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .KafFinal],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 64 ∧ verseTotal .Hebrew v0_16 = 3878 := ⟨rfl, rfl⟩

/-- 1 Kings 1:18 (Pym 33, 1857). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 33 ∧ verseTotal .Hebrew v0_17 = 1857 := ⟨rfl, rfl⟩

/-- 1 Kings 1:19 (Pym 72, 3944). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Shin, .Vav, .Resh],
    [.Vav, .Mem, .Resh, .Yod, .Alef],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Yod, .Alef, .Bet],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 72 ∧ verseTotal .Hebrew v0_18 = 3944 := ⟨rfl, rfl⟩

/-- 1 Kings 1:20 (Pym 58, 2488). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 58 ∧ verseTotal .Hebrew v0_19 = 2488 := ⟨rfl, rfl⟩

/-- 1 Kings 1:21 (Pym 45, 2070). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Shin, .Kaf, .Bet],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Het, .Tet, .Alef, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 45 ∧ verseTotal .Hebrew v0_20 = 2070 := ⟨rfl, rfl⟩

/-- 1 Kings 1:22 (Pym 31, 1629). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Vav, .Dalet, .Nun, .He],
    [.Mem, .Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .Alef]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 31 ∧ verseTotal .Hebrew v0_21 = 1629 := ⟨rfl, rfl⟩

/-- 1 Kings 1:23 (Pym 57, 2685). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 57 ∧ verseTotal .Hebrew v0_22 = 2685 := ⟨rfl, rfl⟩

/-- 1 Kings 1:24 (Pym 50, 2880). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 50 ∧ verseTotal .Hebrew v0_23 = 2880 := ⟨rfl, rfl⟩

/-- 1 Kings 1:25 (Pym 102, 5003). -/
def v0_24 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Resh, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Shin, .Vav, .Resh],
    [.Vav, .Mem, .Resh, .Yod, .Alef],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Shin, .Resh, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 102 ∧ verseTotal .Hebrew v0_24 = 5003 := ⟨rfl, rfl⟩

/-- 1 Kings 1:26 (Pym 49, 1618). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Tsadi, .Dalet, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 49 ∧ verseTotal .Hebrew v0_25 = 1618 := ⟨rfl, rfl⟩

/-- 1 Kings 1:27 (Pym 62, 2897). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 62 ∧ verseTotal .Hebrew v0_26 = 2897 := ⟨rfl, rfl⟩

/-- 1 Kings 1:28 (Pym 53, 3112). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Tav, .Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 53 ∧ verseTotal .Hebrew v0_27 = 3112 := ⟨rfl, rfl⟩

/-- 1 Kings 1:29 (Pym 38, 2600). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .He],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Tsadi, .Resh, .He]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 38 ∧ verseTotal .Hebrew v0_28 = 2600 := ⟨rfl, rfl⟩

/-- 1 Kings 1:30 (Pym 81, 5008). -/
def v0_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .KafFinal],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Tav, .Het, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 81 ∧ verseTotal .Hebrew v0_29 = 5008 := ⟨rfl, rfl⟩

/-- 1 Kings 1:31 (Pym 49, 3965). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Dalet],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Yod, .Het, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 49 ∧ verseTotal .Hebrew v0_30 = 3965 := ⟨rfl, rfl⟩

/-- 1 Kings 1:32 (Pym 65, 2183). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 65 ∧ verseTotal .Hebrew v0_31 = 2183 := ⟨rfl, rfl⟩

/-- 1 Kings 1:33 (Pym 75, 4935). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Resh, .Kaf, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.He, .Pe, .Resh, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Het, .Vav, .NunFinal]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 75 ∧ verseTotal .Hebrew v0_32 = 4935 := ⟨rfl, rfl⟩

/-- 1 Kings 1:34 (Pym 65, 5505). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Het],
    [.Alef, .Tav, .Vav],
    [.Shin, .MemFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Qof, .Ayin, .Tav, .MemFinal],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 65 ∧ verseTotal .Hebrew v0_33 = 5505 := ⟨rfl, rfl⟩

/-- 1 Kings 1:35 (Pym 69, 4459). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 69 ∧ verseTotal .Hebrew v0_34 = 4459 := ⟨rfl, rfl⟩

/-- 1 Kings 1:36 (Pym 53, 1763). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .NunFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 53 ∧ verseTotal .Hebrew v0_35 = 1763 := ⟨rfl, rfl⟩

/-- 1 Kings 1:37 (Pym 58, 2253). -/
def v0_36 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod],
    [.Ayin, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Kaf, .Samekh, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 58 ∧ verseTotal .Hebrew v0_36 = 2253 := ⟨rfl, rfl⟩

/-- 1 Kings 1:38 (Pym 86, 5041). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Het, .Vav, .NunFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 86 ∧ verseTotal .Hebrew v0_37 = 5041 := ⟨rfl, rfl⟩

/-- 1 Kings 1:39 (Pym 71, 4927). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .NunFinal],
    [.He, .Shin, .Mem, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Mem, .Shin, .Het],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Het, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 71 ∧ verseTotal .Hebrew v0_38 = 4927 := ⟨rfl, rfl⟩

/-- 1 Kings 1:40 (Pym 60, 2768). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Mem, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .Bet, .Qof, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Qof, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 60 ∧ verseTotal .Hebrew v0_39 = 2768 := ⟨rfl, rfl⟩

/-- 1 Kings 1:41 (Pym 76, 4472). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Qof, .Vav, .Lamed],
    [.He, .Qof, .Resh, .Yod, .He],
    [.He, .Vav, .Mem, .He]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 76 ∧ verseTotal .Hebrew v0_40 = 4472 := ⟨rfl, rfl⟩

/-- 1 Kings 1:42 (Pym 63, 3768). -/
def v0_41 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Bet, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Tet, .Vav, .Bet],
    [.Tav, .Bet, .Shin, .Resh]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 63 ∧ verseTotal .Hebrew v0_41 = 3768 := ⟨rfl, rfl⟩

/-- 1 Kings 1:43 (Pym 48, 2159). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Alef, .Bet, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 48 ∧ verseTotal .Hebrew v0_42 = 2159 := ⟨rfl, rfl⟩

/-- 1 Kings 1:44 (Pym 78, 5450). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 78 ∧ verseTotal .Hebrew v0_43 = 5450 := ⟨rfl, rfl⟩

/-- 1 Kings 1:45 (Pym 72, 4995). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Gimel, .Het, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .MemFinal],
    [.He, .Qof, .Resh, .Yod, .He],
    [.He, .Vav, .Alef],
    [.He, .Qof, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 72 ∧ verseTotal .Hebrew v0_44 = 4995 := ⟨rfl, rfl⟩

/-- 1 Kings 1:46 (Pym 21, 1023). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 21 ∧ verseTotal .Hebrew v0_45 = 1023 := ⟨rfl, rfl⟩

/-- 1 Kings 1:47 (Pym 91, 4980). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .Nun, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Shin, .Mem, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Kaf, .Samekh, .Alef, .KafFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .Bet]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 91 ∧ verseTotal .Hebrew v0_46 = 4980 := ⟨rfl, rfl⟩

/-- 1 Kings 1:48 (Pym 58, 3589). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Yod],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Tav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 58 ∧ verseTotal .Hebrew v0_47 = 3589 := ⟨rfl, rfl⟩

/-- 1 Kings 1:49 (Pym 42, 2052). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Dalet, .Resh, .Kaf, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 42 ∧ verseTotal .Hebrew v0_48 = 2052 := ⟨rfl, rfl⟩

/-- 1 Kings 1:50 (Pym 42, 2021). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 42 ∧ verseTotal .Hebrew v0_49 = 2021 := ⟨rfl, rfl⟩

/-- 1 Kings 1:51 (Pym 91, 5254). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Het, .Zayin],
    [.Bet, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Yod],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 91 ∧ verseTotal .Hebrew v0_50 = 5254 := ⟨rfl, rfl⟩

/-- 1 Kings 1:52 (Pym 51, 3603). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed],
    [.Mem, .Shin, .Ayin, .Resh, .Tav, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Bet, .Vav],
    [.Vav, .Mem, .Tav]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 51 ∧ verseTotal .Hebrew v0_51 = 3603 := ⟨rfl, rfl⟩

/-- 1 Kings 1:53 (Pym 63, 3681). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Resh, .Dalet, .He, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 63 ∧ verseTotal .Hebrew v0_52 = 3681 := ⟨rfl, rfl⟩

/-- 1 Kings 2:1 (Pym 33, 2091). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 33 ∧ verseTotal .Hebrew v0_53 = 2091 := ⟨rfl, rfl⟩

/-- 1 Kings 2:2 (Pym 31, 2001). -/
def v0_54 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Het, .Zayin, .Qof, .Tav],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Alef, .Yod, .Shin]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 31 ∧ verseTotal .Hebrew v0_54 = 2001 := ⟨rfl, rfl⟩

/-- 1 Kings 2:3 (Pym 107, 12051). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Het, .Qof, .Tav, .Yod, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .Kaf, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Nun, .He],
    [.Shin, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 107 ∧ verseTotal .Hebrew v0_55 = 12051 := ⟨rfl, rfl⟩

/-- 1 Kings 2:4 (Pym 101, 7223). -/
def v0_56 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Alef, .Mem, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 101 ∧ verseTotal .Hebrew v0_56 = 7223 := ⟨rfl, rfl⟩

/-- 1 Kings 2:5 (Pym 138, 11504). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Shin, .Resh, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Vav, .Lamed, .Ayin, .Mem, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Tav, .Resh],
    [.Vav, .Yod, .He, .Resh, .Gimel, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Mem, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Dalet, .Mem, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Het, .Gimel, .Resh, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 138 ∧ verseTotal .Hebrew v0_57 = 11504 := ⟨rfl, rfl⟩

/-- 1 Kings 2:6 (Pym 30, 3362). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Het, .Kaf, .Mem, .Tav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Resh, .Dalet],
    [.Shin, .Yod, .Bet, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .MemFinal],
    [.Shin, .Alef, .Lamed]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 30 ∧ verseTotal .Hebrew v0_58 = 3362 := ⟨rfl, rfl⟩

/-- 1 Kings 2:7 (Pym 67, 3083). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Vav, .He, .Yod, .Vav],
    [.Bet, .Alef, .Kaf, .Lamed, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Bet, .Resh, .Het, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 67 ∧ verseTotal .Hebrew v0_59 = 3083 := ⟨rfl, rfl⟩

/-- 1 Kings 2:8 (Pym 106, 5878). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.He, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Mem, .Bet, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Qof, .Lamed, .Lamed, .Nun, .Yod],
    [.Qof, .Lamed, .Lamed, .He],
    [.Nun, .Mem, .Resh, .Tsadi, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Lamed, .Kaf, .Tav, .Yod],
    [.Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Alef, .Shin, .Bet, .Ayin],
    [.Lamed, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Yod, .Tav, .KafFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 106 ∧ verseTotal .Hebrew v0_60 = 5878 := ⟨rfl, rfl⟩

/-- 1 Kings 2:9 (Pym 58, 6214). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Nun, .Qof, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Het, .Kaf, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Vav],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav, .Vav],
    [.Bet, .Dalet, .MemFinal],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 58 ∧ verseTotal .Hebrew v0_61 = 6214 := ⟨rfl, rfl⟩

/-- 1 Kings 2:10 (Pym 27, 1495). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 27 ∧ verseTotal .Hebrew v0_62 = 1495 := ⟨rfl, rfl⟩

/-- 1 Kings 2:11 (Pym 71, 5565). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 71 ∧ verseTotal .Hebrew v0_63 = 5565 := ⟨rfl, rfl⟩

/-- 1 Kings 2:12 (Pym 32, 1924). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .He],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 32 ∧ verseTotal .Hebrew v0_64 = 1924 := ⟨rfl, rfl⟩

/-- 1 Kings 2:13 (Pym 51, 3473). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Het, .Gimel, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Alef, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 51 ∧ verseTotal .Hebrew v0_65 = 3473 := ⟨rfl, rfl⟩

/-- 1 Kings 2:14 (Pym 22, 1417). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 22 ∧ verseTotal .Hebrew v0_66 = 1417 := ⟨rfl, rfl⟩

/-- 1 Kings 2:15 (Pym 79, 4692). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.He, .Yod, .Tav, .He],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Ayin, .Lamed, .Yod],
    [.Shin, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Samekh, .Bet],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Alef, .Het, .Yod],
    [.Kaf, .Yod],
    [.Mem, .Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 79 ∧ verseTotal .Hebrew v0_67 = 4692 := ⟨rfl, rfl⟩

/-- 1 Kings 2:16 (Pym 45, 4283). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef, .Lamed, .He],
    [.Alef, .Het, .Tav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Bet, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 45 ∧ verseTotal .Hebrew v0_68 = 4283 := ⟨rfl, rfl⟩

/-- 1 Kings 2:17 (Pym 58, 4373). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Resh, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Gimel],
    [.He, .Shin, .Vav, .Nun, .Mem, .Yod, .Tav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 58 ∧ verseTotal .Hebrew v0_69 = 4373 := ⟨rfl, rfl⟩

/-- 1 Kings 2:18 (Pym 31, 1982). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Tet, .Vav, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 31 ∧ verseTotal .Hebrew v0_70 = 1982 := ⟨rfl, rfl⟩

/-- 1 Kings 2:19 (Pym 89, 5846). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Kaf, .Samekh, .Alef],
    [.Lamed, .Alef, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Lamed, .Yod, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 89 ∧ verseTotal .Hebrew v0_71 = 5846 := ⟨rfl, rfl⟩

/-- 1 Kings 2:20 (Pym 70, 5817). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Lamed, .He],
    [.Alef, .Het, .Tav],
    [.Qof, .Tet, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Mem, .Alef, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Alef, .Lamed, .Yod],
    [.Alef, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 70 ∧ verseTotal .Hebrew v0_72 = 5817 := ⟨rfl, rfl⟩

/-- 1 Kings 2:21 (Pym 36, 3110). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Gimel],
    [.He, .Shin, .Nun, .Mem, .Yod, .Tav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 36 ∧ verseTotal .Hebrew v0_73 = 3110 := ⟨rfl, rfl⟩

/-- 1 Kings 2:22 (Pym 110, 6109). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Shin, .Gimel],
    [.He, .Shin, .Nun, .Mem, .Yod, .Tav],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Shin, .Alef, .Lamed, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Het, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Lamed, .Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 110 ∧ verseTotal .Hebrew v0_74 = 6109 := ⟨rfl, rfl⟩

/-- 1 Kings 2:23 (Pym 68, 3269). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .He],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 68 ∧ verseTotal .Hebrew v0_75 = 3269 := ⟨rfl, rfl⟩

/-- 1 Kings 2:24 (Pym 74, 4467). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Nun, .Yod],
    [.Vav, .Yod, .Vav, .Shin, .Yod, .Bet, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .He, .Vav]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 74 ∧ verseTotal .Hebrew v0_76 = 4467 := ⟨rfl, rfl⟩

/-- 1 Kings 2:25 (Pym 40, 1703). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Pe, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 40 ∧ verseTotal .Hebrew v0_77 = 1703 := ⟨rfl, rfl⟩

/-- 1 Kings 2:26 (Pym 109, 8039). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Nun, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Shin, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Kaf, .Yod],
    [.He, .Tav, .Ayin, .Nun, .Yod, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Nun, .He],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 109 ∧ verseTotal .Hebrew v0_78 = 8039 := ⟨rfl, rfl⟩

/-- 1 Kings 2:27 (Pym 60, 4900). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Kaf, .He, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Shin, .Lamed, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 60 ∧ verseTotal .Hebrew v0_79 = 4900 := ⟨rfl, rfl⟩

/-- 1 Kings 2:28 (Pym 82, 2817). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Mem, .Ayin, .He],
    [.Bet, .Alef, .He],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Nun, .Tet, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Tet, .He],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Qof, .Resh, .Nun, .Vav, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 82 ∧ verseTotal .Hebrew v0_80 = 2817 := ⟨rfl, rfl⟩

/-- 1 Kings 2:29 (Pym 76, 2861). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Yod],
    [.Nun, .Samekh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .Gimel, .Ayin],
    [.Bet, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 76 ∧ verseTotal .Hebrew v0_81 = 2861 := ⟨rfl, rfl⟩

/-- 1 Kings 2:30 (Pym 91, 3616). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Pe, .He],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Kaf, .He],
    [.Ayin, .Nun, .Nun, .Yod]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 91 ∧ verseTotal .Hebrew v0_82 = 3616 := ⟨rfl, rfl⟩

/-- 1 Kings 2:31 (Pym 69, 4845). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Pe, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Qof, .Bet, .Resh, .Tav, .Vav],
    [.Vav, .He, .Samekh, .Yod, .Resh, .Tav],
    [.Dalet, .Mem, .Yod],
    [.Het, .Nun, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 69 ∧ verseTotal .Hebrew v0_83 = 4845 := ⟨rfl, rfl⟩

/-- 1 Kings 2:32 (Pym 113, 8088). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Alef, .Shin, .Resh],
    [.Pe, .Gimel, .Ayin],
    [.Bet, .Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .MemFinal],
    [.Vav, .Tet, .Bet, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Alef, .Bet, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Shin, .Alef],
    [.Bet, .NunFinal],
    [.Yod, .Tav, .Resh],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 113 ∧ verseTotal .Hebrew v0_84 = 8088 := ⟨rfl, rfl⟩

/-- 1 Kings 2:33 (Pym 74, 3645). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Vav],
    [.Dalet, .Mem, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Resh, .Alef, .Shin],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Dalet, .Vav, .Dalet],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Kaf, .Samekh, .Alef, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 74 ∧ verseTotal .Hebrew v0_85 = 3645 := ⟨rfl, rfl⟩

/-- 1 Kings 2:34 (Pym 45, 1976). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Pe, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Mem, .Tav, .He, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 45 ∧ verseTotal .Hebrew v0_86 = 1976 := ⟨rfl, rfl⟩

/-- 1 Kings 2:35 (Pym 60, 4917). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .Tav, .Resh]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 60 ∧ verseTotal .Hebrew v0_87 = 4917 := ⟨rfl, rfl⟩

/-- 1 Kings 2:36 (Pym 64, 4700). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Nun, .He],
    [.Vav, .Alef, .Nun, .He]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 64 ∧ verseTotal .Hebrew v0_88 = 4700 := ⟨rfl, rfl⟩

/-- 1 Kings 2:37 (Pym 54, 4619). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Ayin, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.Qof, .Dalet, .Resh, .Vav, .NunFinal],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Dalet, .Mem, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Resh, .Alef, .Shin, .KafFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 54 ∧ verseTotal .Hebrew v0_89 = 4619 := ⟨rfl, rfl⟩

/-- 1 Kings 2:38 (Pym 68, 4141). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 68 ∧ verseTotal .Hebrew v0_90 = 4141 := ⟨rfl, rfl⟩

/-- 1 Kings 2:39 (Pym 76, 4832). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Het, .Vav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Tav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Bet, .Gimel, .Tav]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 76 ∧ verseTotal .Hebrew v0_91 = 4832 := ⟨rfl, rfl⟩

/-- 1 Kings 2:40 (Pym 65, 4759). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Alef, .Tav],
    [.Het, .Mem, .Resh, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Gimel, .Tav, .He],
    [.Alef, .Lamed],
    [.Alef, .Kaf, .Yod, .Shin],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Mem, .Gimel, .Tav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 65 ∧ verseTotal .Hebrew v0_92 = 4759 := ⟨rfl, rfl⟩

/-- 1 Kings 2:41 (Pym 31, 2280). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Gimel, .Tav],
    [.Vav, .Yod, .Shin, .Bet]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 31 ∧ verseTotal .Hebrew v0_93 = 2280 := ⟨rfl, rfl⟩

/-- 1 Kings 2:42 (Pym 109, 7535). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Shin, .Mem, .Ayin, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Shin, .Bet, .Ayin, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Ayin, .Dalet],
    [.Bet, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Nun, .He],
    [.Vav, .Alef, .Nun, .He],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 109 ∧ verseTotal .Hebrew v0_94 = 7535 := ⟨rfl, rfl⟩

/-- 1 Kings 2:43 (Pym 41, 3996). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 41 ∧ verseTotal .Hebrew v0_95 = 3996 := ⟨rfl, rfl⟩

/-- 1 Kings 2:44 (Pym 74, 6364). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Tav, .KafFinal],
    [.Bet, .Resh, .Alef, .Shin, .KafFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 74 ∧ verseTotal .Hebrew v0_96 = 6364 := ⟨rfl, rfl⟩

/-- 1 Kings 2:45 (Pym 42, 1377). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Vav, .Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 42 ∧ verseTotal .Hebrew v0_97 = 1377 := ⟨rfl, rfl⟩

/-- 1 Kings 2:46 (Pym 57, 2246). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Pe, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Nun, .Kaf, .Vav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 57 ∧ verseTotal .Hebrew v0_98 = 2246 := ⟨rfl, rfl⟩

/-- 1 Kings 3:1 (Pym 94, 8319). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Het, .Tav, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 94 ∧ verseTotal .Hebrew v0_99 = 8319 := ⟨rfl, rfl⟩

/-- 1 Kings 3:2 (Pym 44, 2177). -/
def v0_100 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 44 ∧ verseTotal .Hebrew v0_100 = 2177 := ⟨rfl, rfl⟩

/-- 1 Kings 3:3 (Pym 51, 3039). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Het, .Qof, .Vav, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Resh, .Qof],
    [.Bet, .Bet, .Mem, .Vav, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Mem, .Qof, .Tet, .Yod, .Resh]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 51 ∧ verseTotal .Hebrew v0_101 = 3039 := ⟨rfl, rfl⟩

/-- 1 Kings 3:4 (Pym 60, 2115). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Gimel, .Bet, .Ayin, .Nun, .He],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.He, .Bet, .Mem, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Yod, .Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 60 ∧ verseTotal .Hebrew v0_102 = 2115 := ⟨rfl, rfl⟩

/-- 1 Kings 3:5 (Pym 50, 2207). -/
def v0_103 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Shin, .Alef, .Lamed],
    [.Mem, .He],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 50 ∧ verseTotal .Hebrew v0_103 = 2207 := ⟨rfl, rfl⟩

/-- 1 Kings 3:6 (Pym 114, 7725). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Alef, .Mem, .Tav],
    [.Vav, .Bet, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Bet, .Yod, .Shin, .Resh, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Tav, .Shin, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Samekh, .Dalet],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He],
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 114 ∧ verseTotal .Hebrew v0_104 = 7725 := ⟨rfl, rfl⟩

/-- 1 Kings 3:7 (Pym 57, 3958). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Mem, .Lamed, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Qof, .Tet, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Ayin],
    [.Tsadi, .Alef, .Tav],
    [.Vav, .Bet, .Alef]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 57 ∧ verseTotal .Hebrew v0_105 = 3958 := ⟨rfl, rfl⟩

/-- 1 Kings 3:8 (Pym 42, 3349). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Mem, .Resh, .Bet]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 42 ∧ verseTotal .Hebrew v0_106 = 3349 := ⟨rfl, rfl⟩

/-- 1 Kings 3:9 (Pym 61, 3994). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Bet],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .He, .Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Resh, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Kaf, .Bet, .Dalet],
    [.He, .Zayin, .He]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 61 ∧ verseTotal .Hebrew v0_107 = 3994 := ⟨rfl, rfl⟩

/-- 1 Kings 3:10 (Pym 36, 1820). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 36 ∧ verseTotal .Hebrew v0_108 = 1820 := ⟨rfl, rfl⟩

/-- 1 Kings 3:11 (Pym 96, 7903). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Lamed, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Nun, .Pe, .Shin],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Shin, .Alef, .Lamed, .Tav],
    [.Lamed, .KafFinal],
    [.He, .Bet, .Yod, .NunFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 96 ∧ verseTotal .Hebrew v0_109 = 7903 := ⟨rfl, rfl⟩

/-- 1 Kings 3:12 (Pym 66, 3636). -/
def v0_110 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Lamed, .Bet],
    [.Het, .Kaf, .MemFinal],
    [.Vav, .Nun, .Bet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Kaf, .Mem, .Vav, .KafFinal]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 66 ∧ verseTotal .Hebrew v0_110 = 3636 := ⟨rfl, rfl⟩

/-- 1 Kings 3:13 (Pym 56, 4131). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Gimel, .MemFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .KafFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 56 ∧ verseTotal .Hebrew v0_111 = 4131 := ⟨rfl, rfl⟩

/-- 1 Kings 3:14 (Pym 52, 3729). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Het, .Qof, .Yod],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .He, .Alef, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod, .KafFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 52 ∧ verseTotal .Hebrew v0_112 = 3729 := ⟨rfl, rfl⟩

/-- 1 Kings 3:15 (Pym 81, 5307). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .TsadiFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 81 ∧ verseTotal .Hebrew v0_113 = 5307 := ⟨rfl, rfl⟩

/-- 1 Kings 3:16 (Pym 37, 2956). -/
def v0_114 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Bet, .Alef, .Nun, .He],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Zayin, .Nun, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 37 ∧ verseTotal .Hebrew v0_114 = 2956 := ⟨rfl, rfl⟩

/-- 1 Kings 3:17 (Pym 53, 3949). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Dalet],
    [.Vav, .Alef, .Lamed, .Dalet],
    [.Ayin, .Mem, .He],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 53 ∧ verseTotal .Hebrew v0_115 = 3949 := ⟨rfl, rfl⟩

/-- 1 Kings 3:18 (Pym 74, 5445). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Lamed, .Dalet, .Tav, .Yod],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Gimel, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .Resh],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Bet, .Yod, .Tav]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 74 ∧ verseTotal .Hebrew v0_116 = 5445 := ⟨rfl, rfl⟩

/-- 1 Kings 3:19 (Pym 29, 2251). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .NunFinal],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 29 ∧ verseTotal .Hebrew v0_117 = 2251 := ⟨rfl, rfl⟩

/-- 1 Kings 3:20 (Pym 69, 5289). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Mem, .Alef, .Tsadi, .Lamed, .Yod],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Yod, .Shin, .Nun, .He],
    [.Vav, .Tav, .Shin, .Kaf, .Yod, .Bet, .He, .Vav],
    [.Bet, .Het, .Yod, .Qof, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .He],
    [.He, .Mem, .Tav],
    [.He, .Shin, .Kaf, .Yod, .Bet, .He],
    [.Bet, .Het, .Yod, .Qof, .Yod]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 69 ∧ verseTotal .Hebrew v0_118 = 5289 := ⟨rfl, rfl⟩

/-- 1 Kings 3:21 (Pym 60, 3625). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .He, .Yod, .Nun, .Yod, .Qof],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tav],
    [.Vav, .Alef, .Tav, .Bet, .Vav, .Nun, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 60 ∧ verseTotal .Hebrew v0_119 = 3625 := ⟨rfl, rfl⟩

/-- 1 Kings 3:22 (Pym 71, 4897). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.He, .Alef, .Het, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.He, .Het, .Yod],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.He, .Mem, .Tav],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Nun, .KafFinal],
    [.He, .Mem, .Tav],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Het, .Yod],
    [.Vav, .Tav, .Dalet, .Bet, .Resh, .Nun, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 71 ∧ verseTotal .Hebrew v0_120 = 4897 := ⟨rfl, rfl⟩

/-- 1 Kings 3:23 (Pym 56, 3745). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Zayin, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Het, .Yod],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.He, .Mem, .Tav],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Nun, .KafFinal],
    [.He, .Mem, .Tav],
    [.Vav, .Bet, .Nun, .Yod],
    [.He, .Het, .Yod]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 56 ∧ verseTotal .Hebrew v0_121 = 3745 := ⟨rfl, rfl⟩

/-- 1 Kings 3:24 (Pym 34, 1221). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Qof, .Het, .Vav],
    [.Lamed, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Het, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 34 ∧ verseTotal .Hebrew v0_122 = 1221 := ⟨rfl, rfl⟩

/-- 1 Kings 3:25 (Pym 52, 3845). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Gimel, .Zayin, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.He, .Het, .Yod],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod],
    [.Lamed, .Alef, .Het, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tsadi, .Yod],
    [.Lamed, .Alef, .Het, .Tav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 52 ∧ verseTotal .Hebrew v0_123 = 3845 := ⟨rfl, rfl⟩

/-- 1 Kings 3:26 (Pym 105, 6976). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.He, .Het, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Mem, .Resh, .Vav],
    [.Resh, .Het, .Mem, .Yod, .He],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tav, .Nun, .Vav],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Vav, .Dalet],
    [.He, .Het, .Yod],
    [.Vav, .He, .Mem, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Alef, .Mem, .Resh, .Tav],
    [.Gimel, .MemFinal],
    [.Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Gimel, .Zayin, .Resh, .Vav]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 105 ∧ verseTotal .Hebrew v0_124 = 6976 := ⟨rfl, rfl⟩

/-- 1 Kings 3:27 (Pym 46, 2864). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .Vav],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Vav, .Dalet],
    [.He, .Het, .Yod],
    [.Vav, .He, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Yod, .Tav, .He, .Vav],
    [.He, .Yod, .Alef],
    [.Alef, .Mem, .Vav]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 46 ∧ verseTotal .Hebrew v0_125 = 2864 := ⟨rfl, rfl⟩

/-- 1 Kings 3:28 (Pym 73, 5707). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Tet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Het, .Kaf, .Mem, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 73 ∧ verseTotal .Hebrew v0_126 = 5707 := ⟨rfl, rfl⟩

/-- 1 Kings 4:1 (Pym 24, 1282). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 24 ∧ verseTotal .Hebrew v0_127 = 1282 := ⟨rfl, rfl⟩

/-- 1 Kings 4:2 (Pym 30, 1764). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 30 ∧ verseTotal .Hebrew v0_128 = 1764 := ⟨rfl, rfl⟩

/-- 1 Kings 4:3 (Pym 43, 2225). -/
def v0_129 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Het, .Resh, .PeFinal],
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Yod, .Shin, .Alef],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Lamed, .Vav, .Dalet],
    [.He, .Mem, .Zayin, .Kaf, .Yod, .Resh]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 43 ∧ verseTotal .Hebrew v0_129 = 2225 := ⟨rfl, rfl⟩

/-- 1 Kings 4:4 (Pym 36, 1384). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 36 ∧ verseTotal .Hebrew v0_130 = 1384 := ⟨rfl, rfl⟩

/-- 1 Kings 4:5 (Pym 40, 2175). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Zayin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Zayin, .Bet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .He, .NunFinal],
    [.Resh, .Ayin, .He],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 40 ∧ verseTotal .Hebrew v0_131 = 2175 := ⟨rfl, rfl⟩

/-- 1 Kings 4:6 (Pym 30, 1687). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Resh, .MemFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Samekh]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 30 ∧ verseTotal .Hebrew v0_132 = 1687 := ⟨rfl, rfl⟩

/-- 1 Kings 4:7 (Pym 67, 4639). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Het, .Dalet, .Shin],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Lamed, .Kaf, .Lamed]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 67 ∧ verseTotal .Hebrew v0_133 = 4639 := ⟨rfl, rfl⟩

/-- 1 Kings 4:8 (Pym 22, 1632). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Resh],
    [.Bet, .He, .Resh],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 22 ∧ verseTotal .Hebrew v0_134 = 1632 := ⟨rfl, rfl⟩

/-- 1 Kings 4:9 (Pym 36, 2729). -/
def v0_135 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Dalet, .Qof, .Resh],
    [.Bet, .Mem, .Qof, .TsadiFinal],
    [.Vav, .Bet, .Shin, .Ayin, .Lamed, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Alef, .Yod, .Lamed, .Vav, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Het, .Nun, .NunFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 36 ∧ verseTotal .Hebrew v0_135 = 2729 := ⟨rfl, rfl⟩

/-- 1 Kings 4:10 (Pym 25, 1731). -/
def v0_136 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Het, .Samekh, .Dalet],
    [.Bet, .Alef, .Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Shin, .Kaf, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Pe, .Resh]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 25 ∧ verseTotal .Hebrew v0_136 = 1731 := ⟨rfl, rfl⟩

/-- 1 Kings 4:11 (Pym 35, 2964). -/
def v0_137 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Tav],
    [.Dalet, .Alef, .Resh],
    [.Tet, .Pe, .Tav],
    [.Bet, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 35 ∧ verseTotal .Hebrew v0_137 = 2964 := ⟨rfl, rfl⟩

/-- 1 Kings 4:12 (Pym 81, 5890). -/
def v0_138 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Nun, .Alef],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Lamed, .Vav, .Dalet],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Lamed],
    [.Tsadi, .Resh, .Tav, .Nun, .He],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Yod, .Zayin, .Resh, .Ayin, .Alef, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.Shin, .Alef, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Het, .Vav, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Qof, .Mem, .Ayin, .MemFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 81 ∧ verseTotal .Hebrew v0_138 = 5890 := ⟨rfl, rfl⟩

/-- 1 Kings 4:13 (Pym 78, 6327). -/
def v0_139 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Resh, .Mem, .Tav],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Vav],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Lamed, .Vav],
    [.Het, .Bet, .Lamed],
    [.Alef, .Resh, .Gimel, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .Bet, .Resh, .Yod, .Het],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 78 ∧ verseTotal .Hebrew v0_139 = 6327 := ⟨rfl, rfl⟩

/-- 1 Kings 4:14 (Pym 17, 355). -/
def v0_140 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Alef],
    [.Mem, .Het, .Nun, .Yod, .Mem, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 17 ∧ verseTotal .Hebrew v0_140 = 355 := ⟨rfl, rfl⟩

/-- 1 Kings 4:15 (Pym 36, 3240). -/
def v0_141 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod, .Mem, .Ayin, .TsadiFinal],
    [.Bet, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Shin, .Mem, .Tav],
    [.Bet, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 36 ∧ verseTotal .Hebrew v0_141 = 3240 := ⟨rfl, rfl⟩

/-- 1 Kings 4:16 (Pym 20, 1516). -/
def v0_142 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Nun, .Alef],
    [.Bet, .NunFinal],
    [.Het, .Vav, .Shin, .Yod],
    [.Bet, .Alef, .Shin, .Resh],
    [.Vav, .Bet, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 20 ∧ verseTotal .Hebrew v0_142 = 1516 := ⟨rfl, rfl⟩

/-- 1 Kings 4:17 (Pym 18, 1588). -/
def v0_143 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Vav, .Het],
    [.Bet, .Yod, .Shin, .Shin, .Kaf, .Resh]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 18 ∧ verseTotal .Hebrew v0_143 = 1588 := ⟨rfl, rfl⟩

/-- 1 Kings 4:18 (Pym 15, 658). -/
def v0_144 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Alef],
    [.Bet, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 15 ∧ verseTotal .Hebrew v0_144 = 658 := ⟨rfl, rfl⟩

/-- 1 Kings 4:19 (Pym 57, 3130). -/
def v0_145 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Ayin, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Nun, .Tsadi, .Yod, .Bet],
    [.Alef, .Het, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 57 ∧ verseTotal .Hebrew v0_145 = 3130 := ⟨rfl, rfl⟩

/-- 1 Kings 4:20 (Pym 46, 3042). -/
def v0_146 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Het, .Yod, .MemFinal]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 46 ∧ verseTotal .Hebrew v0_146 = 3042 := ⟨rfl, rfl⟩

/-- 1 Kings 5:1 (Pym 79, 4920). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .He],
    [.He, .Yod, .He],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Nun, .He, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Gimel, .Shin, .Yod, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 79 ∧ verseTotal .Hebrew v0_147 = 4920 := ⟨rfl, rfl⟩

/-- 1 Kings 5:2 (Pym 38, 2997). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Kaf, .Resh],
    [.Samekh, .Lamed, .Tav],
    [.Vav, .Shin, .Shin, .Yod, .MemFinal],
    [.Kaf, .Resh],
    [.Qof, .Mem, .Het]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 38 ∧ verseTotal .Hebrew v0_148 = 2997 := ⟨rfl, rfl⟩

/-- 1 Kings 5:3 (Pym 61, 3605). -/
def v0_149 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh, .He],
    [.Bet, .Qof, .Resh],
    [.Bet, .Resh, .Alef, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh],
    [.Resh, .Ayin, .Yod],
    [.Vav, .Mem, .Alef, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Alef, .Yod, .Lamed],
    [.Vav, .Tsadi, .Bet, .Yod],
    [.Vav, .Yod, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Bet, .Resh, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Bet, .Vav, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 61 ∧ verseTotal .Hebrew v0_149 = 3605 := ⟨rfl, rfl⟩

/-- 1 Kings 5:4 (Pym 66, 3199). -/
def v0_150 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Resh, .Dalet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Mem, .Tav, .Pe, .Samekh, .Het],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Zayin, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 66 ∧ verseTotal .Hebrew v0_150 = 3199 := ⟨rfl, rfl⟩

/-- 1 Kings 5:5 (Pym 59, 5107). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Tet, .Het],
    [.Alef, .Yod, .Shin],
    [.Tav, .Het, .Tav],
    [.Gimel, .Pe, .Nun, .Vav],
    [.Vav, .Tav, .Het, .Tav],
    [.Tav, .Alef, .Nun, .Tav, .Vav],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 59 ∧ verseTotal .Hebrew v0_151 = 5107 := ⟨rfl, rfl⟩

/-- 1 Kings 5:6 (Pym 49, 3668). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Resh, .Vav, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 49 ∧ verseTotal .Hebrew v0_152 = 3668 := ⟨rfl, rfl⟩

/-- 1 Kings 5:7 (Pym 66, 4030). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .Vav],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Yod, .Shin],
    [.Het, .Dalet, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Dalet, .Resh, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 66 ∧ verseTotal .Hebrew v0_153 = 4030 := ⟨rfl, rfl⟩

/-- 1 Kings 5:8 (Pym 52, 3734). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Bet, .NunFinal],
    [.Lamed, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Resh, .Kaf, .Shin],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 52 ∧ verseTotal .Hebrew v0_154 = 3734 := ⟨rfl, rfl⟩

/-- 1 Kings 5:9 (Pym 52, 3504). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Resh, .Het, .Bet],
    [.Lamed, .Bet],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 52 ∧ verseTotal .Hebrew v0_155 = 3504 := ⟨rfl, rfl⟩

/-- 1 Kings 5:10 (Pym 38, 3159). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Bet],
    [.Het, .Kaf, .Mem, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Het, .Kaf, .Mem, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 38 ∧ verseTotal .Hebrew v0_156 = 3159 := ⟨rfl, rfl⟩

/-- 1 Kings 5:11 (Pym 64, 2170). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Mem, .Alef, .Yod, .Tav, .NunFinal],
    [.He, .Alef, .Zayin, .Resh, .Het, .Yod],
    [.Vav, .He, .Yod, .Mem, .NunFinal],
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Vav, .Dalet, .Resh, .Dalet, .Ayin],
    [.Bet, .Nun, .Yod],
    [.Mem, .Het, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Mem, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 64 ∧ verseTotal .Hebrew v0_157 = 2170 := ⟨rfl, rfl⟩

/-- 1 Kings 5:12 (Pym 33, 2800). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Yod, .Resh, .Vav],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed, .PeFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 33 ∧ verseTotal .Hebrew v0_158 = 2800 := ⟨rfl, rfl⟩

/-- 1 Kings 5:13 (Pym 79, 3961). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .Zayin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Alef, .Zayin, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Resh, .Mem, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.He, .Dalet, .Gimel, .Yod, .MemFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 79 ∧ verseTotal .Hebrew v0_159 = 3961 := ⟨rfl, rfl⟩

/-- 1 Kings 5:14 (Pym 54, 4643). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .Vav]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 54 ∧ verseTotal .Hebrew v0_160 = 4643 := ⟨rfl, rfl⟩

/-- 1 Kings 5:15 (Pym 77, 4595). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .Het, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet],
    [.He, .Yod, .He],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 77 ∧ verseTotal .Hebrew v0_161 = 4595 := ⟨rfl, rfl⟩

/-- 1 Kings 5:16 (Pym 19, 1289). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Lamed],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 19 ∧ verseTotal .Hebrew v0_162 = 1289 := ⟨rfl, rfl⟩

/-- 1 Kings 5:17 (Pym 82, 6565). -/
def v0_163 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Bet, .He, .Vav],
    [.Ayin, .Dalet],
    [.Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Vav]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 82 ∧ verseTotal .Hebrew v0_163 = 6565 := ⟨rfl, rfl⟩

/-- 1 Kings 5:18 (Pym 38, 1690). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Yod],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Tet, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Pe, .Gimel, .Ayin],
    [.Resh, .Ayin]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 38 ∧ verseTotal .Hebrew v0_164 = 1690 := ⟨rfl, rfl⟩

/-- 1 Kings 5:19 (Pym 85, 5725). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Nun, .Yod],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 85 ∧ verseTotal .Hebrew v0_165 = 5725 := ⟨rfl, rfl⟩

/-- 1 Kings 5:20 (Pym 105, 6977). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Tsadi, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Kaf, .Resh, .Tav],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Kaf, .Tsadi, .Dalet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 105 ∧ verseTotal .Hebrew v0_166 = 6977 := ⟨rfl, rfl⟩

/-- 1 Kings 5:21 (Pym 73, 4296). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Shin, .Mem, .Het],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Bet],
    [.He, .Zayin, .He]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 73 ∧ verseTotal .Hebrew v0_167 = 4296 := ⟨rfl, rfl⟩

/-- 1 Kings 5:22 (Pym 71, 6042). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .KafFinal],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tsadi, .Yod],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 71 ∧ verseTotal .Hebrew v0_168 = 6042 := ⟨rfl, rfl⟩

/-- 1 Kings 5:23 (Pym 93, 8496). -/
def v0_169 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Yod, .Mem, .MemFinal],
    [.Dalet, .Bet, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Nun, .Pe, .Tsadi, .Tav, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Alef],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Het, .Pe, .Tsadi, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Tav, .Yod]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 93 ∧ verseTotal .Hebrew v0_169 = 8496 := ⟨rfl, rfl⟩

/-- 1 Kings 5:24 (Pym 41, 2596). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Yod, .Resh, .Vav, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Vav]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 41 ∧ verseTotal .Hebrew v0_170 = 2596 := ⟨rfl, rfl⟩

/-- 1 Kings 5:25 (Pym 72, 7051). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Het, .Yod, .Resh, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Resh],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed, .Tav],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Resh],
    [.Shin, .Mem, .NunFinal],
    [.Kaf, .Tav, .Yod, .Tav],
    [.Kaf, .He],
    [.Yod, .Tav, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Het, .Yod, .Resh, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 72 ∧ verseTotal .Hebrew v0_171 = 7051 := ⟨rfl, rfl⟩

/-- 1 Kings 5:26 (Pym 63, 4596). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 63 ∧ verseTotal .Hebrew v0_172 = 4596 := ⟨rfl, rfl⟩

/-- 1 Kings 5:27 (Pym 40, 2555). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Samekh],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Samekh],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 40 ∧ verseTotal .Hebrew v0_173 = 2555 := ⟨rfl, rfl⟩

/-- 1 Kings 5:28 (Pym 70, 4697). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Het, .Dalet, .Shin],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Samekh]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 70 ∧ verseTotal .Hebrew v0_174 = 4697 := ⟨rfl, rfl⟩

/-- 1 Kings 5:29 (Pym 38, 2276). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Nun, .Shin, .Alef],
    [.Samekh, .Bet, .Lamed],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Tsadi, .Bet],
    [.Bet, .He, .Resh]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 38 ∧ verseTotal .Hebrew v0_175 = 2276 := ⟨rfl, rfl⟩

/-- 1 Kings 5:30 (Pym 65, 5058). -/
def v0_176 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Shin, .Resh, .Yod],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 65 ∧ verseTotal .Hebrew v0_176 = 5058 := ⟨rfl, rfl⟩

/-- 1 Kings 5:31 (Pym 49, 2728). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Vav, .Tav],
    [.Lamed, .Yod, .Samekh, .Dalet],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.Gimel, .Zayin, .Yod, .Tav]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 49 ∧ verseTotal .Hebrew v0_177 = 2728 := ⟨rfl, rfl⟩

/-- 1 Kings 5:32 (Pym 56, 2393). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Samekh, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Het, .Yod, .Resh, .Vav, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Yod, .Nun, .Vav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 56 ∧ verseTotal .Hebrew v0_178 = 2393 := ⟨rfl, rfl⟩

/-- 1 Kings 6:1 (Pym 103, 7502). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.Zayin, .Vav],
    [.He, .Vav, .Alef],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 103 ∧ verseTotal .Hebrew v0_179 = 7502 := ⟨rfl, rfl⟩

/-- 1 Kings 6:2 (Pym 59, 4556). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 59 ∧ verseTotal .Hebrew v0_180 = 4556 := ⟨rfl, rfl⟩

/-- 1 Kings 6:3 (Pym 63, 4061). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Yod, .Kaf, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Het, .Bet],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 63 ∧ verseTotal .Hebrew v0_181 = 4061 := ⟨rfl, rfl⟩

/-- 1 Kings 6:4 (Pym 23, 1562). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Het, .Lamed, .Vav, .Nun, .Yod],
    [.Shin, .Qof, .Pe, .Yod, .MemFinal],
    [.Alef, .Tet, .Mem, .Yod, .MemFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 23 ∧ verseTotal .Hebrew v0_182 = 1562 := ⟨rfl, rfl⟩

/-- 1 Kings 6:5 (Pym 60, 4156). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Lamed],
    [.Qof, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Yod, .Tsadi, .Vav, .Ayin],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Alef, .Tav],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Lamed, .Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 60 ∧ verseTotal .Hebrew v0_183 = 4156 := ⟨rfl, rfl⟩

/-- 1 Kings 6:6 (Pym 99, 8212). -/
def v0_184 : VerseOf .Hebrew := [
    [.He, .Yod, .Tsadi, .Vav, .Ayin],
    [.He, .Tav, .Het, .Tav, .Nun, .He],
    [.Het, .Mem, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .He, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Shin, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .He, .Shin, .Lamed, .Yod, .Shin, .Yod, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Kaf, .Yod],
    [.Mem, .Gimel, .Resh, .Ayin, .Vav, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Het, .Vav, .Tsadi, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Het, .Zayin],
    [.Bet, .Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 99 ∧ verseTotal .Hebrew v0_184 = 8212 := ⟨rfl, rfl⟩

/-- 1 Kings 6:7 (Pym 62, 4137). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Bet, .He, .Bet, .Nun, .Tav, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Samekh, .Ayin],
    [.Nun, .Bet, .Nun, .He],
    [.Vav, .Mem, .Qof, .Bet, .Vav, .Tav],
    [.Vav, .He, .Gimel, .Resh, .Zayin, .NunFinal],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Bet, .He, .Bet, .Nun, .Tav, .Vav]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 62 ∧ verseTotal .Hebrew v0_185 = 4137 := ⟨rfl, rfl⟩

/-- 1 Kings 6:8 (Pym 64, 4768). -/
def v0_186 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Het],
    [.He, .Tsadi, .Lamed, .Ayin],
    [.He, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Vav, .Bet, .Lamed, .Vav, .Lamed, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Vav, .Mem, .NunFinal],
    [.He, .Tav, .Yod, .Kaf, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 64 ∧ verseTotal .Hebrew v0_186 = 4768 := ⟨rfl, rfl⟩

/-- 1 Kings 6:9 (Pym 42, 3212). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed, .He, .Vav],
    [.Vav, .Yod, .Samekh, .Pe, .NunFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Gimel, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Dalet, .Resh, .Tav],
    [.Bet, .Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 42 ∧ verseTotal .Hebrew v0_187 = 3212 := ⟨rfl, rfl⟩

/-- 1 Kings 6:10 (Pym 51, 3844). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Tsadi, .Vav, .Ayin],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 51 ∧ verseTotal .Hebrew v0_188 = 3844 := ⟨rfl, rfl⟩

/-- 1 Kings 6:11 (Pym 21, 940). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 21 ∧ verseTotal .Hebrew v0_189 = 940 := ⟨rfl, rfl⟩

/-- 1 Kings 6:12 (Pym 91, 9294). -/
def v0_190 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .He],
    [.Alef, .MemFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Bet, .Het, .Qof, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 91 ∧ verseTotal .Hebrew v0_190 = 9294 := ⟨rfl, rfl⟩

/-- 1 Kings 6:13 (Pym 35, 2996). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 35 ∧ verseTotal .Hebrew v0_191 = 2996 := ⟨rfl, rfl⟩

/-- 1 Kings 6:14 (Pym 20, 1338). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed, .He, .Vav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 20 ∧ verseTotal .Hebrew v0_192 = 1338 := ⟨rfl, rfl⟩

/-- 1 Kings 6:15 (Pym 86, 8244). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Bet, .Yod, .Tav, .He],
    [.Bet, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Mem, .Qof, .Resh, .Qof, .Ayin],
    [.He, .Bet, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Samekh, .Pe, .NunFinal],
    [.Tsadi, .Pe, .He],
    [.Ayin, .TsadiFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav],
    [.Qof, .Resh, .Qof, .Ayin],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 86 ∧ verseTotal .Hebrew v0_193 = 8244 := ⟨rfl, rfl⟩

/-- 1 Kings 6:16 (Pym 76, 6149). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Mem, .Yod, .Resh, .Kaf, .Vav, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Bet, .Tsadi, .Lamed, .Ayin, .Vav, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Resh, .Qof, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Qof, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Dalet, .Bet, .Yod, .Resh],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 76 ∧ verseTotal .Hebrew v0_194 = 6149 := ⟨rfl, rfl⟩

/-- 1 Kings 6:17 (Pym 30, 1066). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Yod, .He],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Vav, .Alef],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 30 ∧ verseTotal .Hebrew v0_195 = 1066 := ⟨rfl, rfl⟩

/-- 1 Kings 6:18 (Pym 51, 2961). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Zayin],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Pe, .Nun, .Yod, .Mem, .He],
    [.Mem, .Qof, .Lamed, .Ayin, .Tav],
    [.Pe, .Qof, .Ayin, .Yod, .MemFinal],
    [.Vav, .Pe, .Tet, .Vav, .Resh, .Yod],
    [.Tsadi, .Tsadi, .Yod, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Alef, .Resh, .Zayin],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Bet, .NunFinal],
    [.Nun, .Resh, .Alef, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 51 ∧ verseTotal .Hebrew v0_196 = 2961 := ⟨rfl, rfl⟩

/-- 1 Kings 6:19 (Pym 43, 3893). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Yod, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .Mem, .He],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Tav, .Tav, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 43 ∧ verseTotal .Hebrew v0_197 = 3893 := ⟨rfl, rfl⟩

/-- 1 Kings 6:20 (Pym 71, 4321). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Resh, .Zayin]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 71 ∧ verseTotal .Hebrew v0_198 = 4321 := ⟨rfl, rfl⟩

/-- 1 Kings 6:21 (Pym 60, 3909). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .Mem, .He],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Resh, .Tav, .Yod, .Qof, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 60 ∧ verseTotal .Hebrew v0_199 = 3909 := ⟨rfl, rfl⟩

/-- 1 Kings 6:22 (Pym 47, 3098). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Bet, .Yod, .Resh],
    [.Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 47 ∧ verseTotal .Hebrew v0_200 = 3098 := ⟨rfl, rfl⟩

/-- 1 Kings 6:23 (Pym 36, 3371). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Dalet, .Bet, .Yod, .Resh],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 36 ∧ verseTotal .Hebrew v0_201 = 3371 := ⟨rfl, rfl⟩

/-- 1 Kings 6:24 (Pym 70, 6208). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Qof, .Tsadi, .Vav, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Kaf, .Nun, .Pe, .Yod, .Vav]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 70 ∧ verseTotal .Hebrew v0_202 = 6208 := ⟨rfl, rfl⟩

/-- 1 Kings 6:25 (Pym 40, 2558). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Shin, .Nun, .Yod],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Qof, .Tsadi, .Bet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 40 ∧ verseTotal .Hebrew v0_203 = 2558 := ⟨rfl, rfl⟩

/-- 1 Kings 6:26 (Pym 32, 2089). -/
def v0_204 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Tav],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Alef, .Het, .Dalet],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Kaf, .NunFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 32 ∧ verseTotal .Hebrew v0_204 = 2089 := ⟨rfl, rfl⟩

/-- 1 Kings 6:27 (Pym 113, 8482). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Vav, .Yod, .Pe, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Gimel, .Ayin],
    [.Kaf, .Nun, .PeFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Qof, .Yod, .Resh],
    [.Vav, .Kaf, .Nun, .PeFinal],
    [.He, .Kaf, .Resh, .Vav, .Bet],
    [.He, .Shin, .Nun, .Yod],
    [.Nun, .Gimel, .Ayin, .Tav],
    [.Bet, .Qof, .Yod, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Nun, .Gimel, .Ayin, .Tav],
    [.Kaf, .Nun, .PeFinal],
    [.Alef, .Lamed],
    [.Kaf, .Nun, .PeFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 113 ∧ verseTotal .Hebrew v0_205 = 8482 := ⟨rfl, rfl⟩

/-- 1 Kings 6:28 (Pym 16, 884). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .PeFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 16 ∧ verseTotal .Hebrew v0_206 = 884 := ⟨rfl, rfl⟩

/-- 1 Kings 6:29 (Pym 65, 5357). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Samekh, .Bet],
    [.Qof, .Lamed, .Ayin],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Mem, .Qof, .Lamed, .Ayin, .Vav, .Tav],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Tav],
    [.Vav, .Pe, .Tet, .Vav, .Resh, .Yod],
    [.Tsadi, .Tsadi, .Yod, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Yod, .Tsadi, .Vav, .NunFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 65 ∧ verseTotal .Hebrew v0_207 = 5357 := ⟨rfl, rfl⟩

/-- 1 Kings 6:30 (Pym 30, 1898). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Qof, .Resh, .Qof, .Ayin],
    [.He, .Bet, .Yod, .Tav],
    [.Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Lamed, .Pe, .Nun, .Yod, .Mem, .He],
    [.Vav, .Lamed, .Het, .Yod, .Tsadi, .Vav, .NunFinal]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 30 ∧ verseTotal .Hebrew v0_208 = 1898 := ⟨rfl, rfl⟩

/-- 1 Kings 6:31 (Pym 40, 4161). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Tav, .Het],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Ayin, .Shin, .He],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.He, .Alef, .Yod, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Vav, .Tav],
    [.Het, .Mem, .Shin, .Yod, .Tav]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 40 ∧ verseTotal .Hebrew v0_209 = 4161 := ⟨rfl, rfl⟩

/-- 1 Kings 6:32 (Pym 87, 7369). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Vav, .Qof, .Lamed, .Ayin],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Qof, .Lamed, .Ayin, .Vav, .Tav],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Pe, .Tet, .Vav, .Resh, .Yod],
    [.Tsadi, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Tav, .Mem, .Resh, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 87 ∧ verseTotal .Hebrew v0_210 = 7369 := ⟨rfl, rfl⟩

/-- 1 Kings 6:33 (Pym 35, 3188). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Pe, .Tav, .Het],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Mem, .Zayin, .Vav, .Zayin, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Mem, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .Tav]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 35 ∧ verseTotal .Hebrew v0_211 = 3188 := ⟨rfl, rfl⟩

/-- 1 Kings 6:34 (Pym 64, 5803). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Tsadi, .Lamed, .Ayin, .Yod, .MemFinal],
    [.He, .Dalet, .Lamed, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Gimel, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.He, .Dalet, .Lamed, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Gimel, .Lamed, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 64 ∧ verseTotal .Hebrew v0_212 = 5803 := ⟨rfl, rfl⟩

/-- 1 Kings 6:35 (Pym 43, 3074). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Lamed, .Ayin],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Tav, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .Pe, .Tet, .Resh, .Yod],
    [.Tsadi, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Yod, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Het, .Qof, .He]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 43 ∧ verseTotal .Hebrew v0_213 = 3074 := ⟨rfl, rfl⟩

/-- 1 Kings 6:36 (Pym 42, 4146). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Shin, .Lamed, .Shin, .He],
    [.Tet, .Vav, .Resh, .Yod],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Vav, .Tet, .Vav, .Resh],
    [.Kaf, .Resh, .Tav, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 42 ∧ verseTotal .Hebrew v0_214 = 4146 := ⟨rfl, rfl⟩

/-- 1 Kings 6:37 (Pym 27, 1799). -/
def v0_215 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Yod, .Samekh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Resh, .Het],
    [.Zayin, .Vav]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 27 ∧ verseTotal .Hebrew v0_215 = 1799 := ⟨rfl, rfl⟩

/-- 1 Kings 6:38 (Pym 70, 4500). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Bet, .Yod, .Resh, .Het],
    [.Bet, .Vav, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Tet, .Vav],
    [.Vav, .Yod, .Bet, .Nun, .He, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 70 ∧ verseTotal .Hebrew v0_216 = 4500 := ⟨rfl, rfl⟩

/-- 1 Kings 7:1 (Pym 36, 3752). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 36 ∧ verseTotal .Hebrew v0_217 = 3752 := ⟨rfl, rfl⟩

/-- 1 Kings 7:2 (Pym 96, 6129). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Tet, .Vav, .Resh, .Yod],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Resh, .Tav, .Vav, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 96 ∧ verseTotal .Hebrew v0_218 = 6129 := ⟨rfl, rfl⟩

/-- 1 Kings 7:3 (Pym 53, 3882). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Pe, .NunFinal],
    [.Bet, .Alef, .Resh, .Zayin],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Lamed, .Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.He, .Tet, .Vav, .Resh]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 53 ∧ verseTotal .Hebrew v0_219 = 3882 := ⟨rfl, rfl⟩

/-- 1 Kings 7:4 (Pym 34, 2463). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Qof, .Pe, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Het, .Zayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 34 ∧ verseTotal .Hebrew v0_220 = 2463 := ⟨rfl, rfl⟩

/-- 1 Kings 7:5 (Pym 47, 2981). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Pe, .Tav, .Het, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Zayin, .Vav, .Zayin, .Vav, .Tav],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Qof, .PeFinal],
    [.Vav, .Mem, .Vav, .Lamed],
    [.Mem, .Het, .Zayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Zayin, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 47 ∧ verseTotal .Hebrew v0_221 = 2981 := ⟨rfl, rfl⟩

/-- 1 Kings 7:6 (Pym 70, 3554). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 70 ∧ verseTotal .Hebrew v0_222 = 3554 := ⟨rfl, rfl⟩

/-- 1 Kings 7:7 (Pym 51, 3765). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Kaf, .Samekh, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Pe, .Tet],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .MemFinal],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Shin, .He],
    [.Vav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .Zayin],
    [.Mem, .He, .Qof, .Resh, .Qof, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Qof, .Resh, .Qof, .Ayin]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 51 ∧ verseTotal .Hebrew v0_223 = 3765 := ⟨rfl, rfl⟩

/-- 1 Kings 7:8 (Pym 74, 6238). -/
def v0_224 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Het, .Tsadi, .Resh],
    [.He, .Alef, .Het, .Resh, .Tav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Alef, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.He, .Zayin, .He],
    [.He, .Yod, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 74 ∧ verseTotal .Hebrew v0_224 = 6238 := ⟨rfl, rfl⟩

/-- 1 Kings 7:9 (Pym 72, 4796). -/
def v0_225 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Tav],
    [.Kaf, .Mem, .Dalet, .Tav],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Mem, .Gimel, .Resh, .Resh, .Vav, .Tav],
    [.Bet, .Mem, .Gimel, .Resh, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Het, .Vav, .TsadiFinal],
    [.Vav, .Mem, .Mem, .Samekh, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Tet, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Mem, .Het, .Vav, .TsadiFinal],
    [.Ayin, .Dalet],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 72 ∧ verseTotal .Hebrew v0_225 = 4796 := ⟨rfl, rfl⟩

/-- 1 Kings 7:10 (Pym 49, 3476). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod, .Samekh, .Dalet],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Nun, .He],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 49 ∧ verseTotal .Hebrew v0_226 = 3476 := ⟨rfl, rfl⟩

/-- 1 Kings 7:11 (Pym 30, 2144). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Resh, .Vav, .Tav],
    [.Kaf, .Mem, .Dalet, .Vav, .Tav],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Vav, .Alef, .Resh, .Zayin]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 30 ∧ verseTotal .Hebrew v0_227 = 2144 := ⟨rfl, rfl⟩

/-- 1 Kings 7:12 (Pym 68, 5141). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Lamed, .Shin, .He],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Vav, .Tet, .Vav, .Resh],
    [.Kaf, .Resh, .Tav, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Vav, .Lamed, .Alef, .Lamed, .MemFinal],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 68 ∧ verseTotal .Hebrew v0_228 = 5141 := ⟨rfl, rfl⟩

/-- 1 Kings 7:13 (Pym 26, 1937). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Tsadi, .Resh]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 26 ∧ verseTotal .Hebrew v0_229 = 1937 := ⟨rfl, rfl⟩

/-- 1 Kings 7:14 (Pym 114, 8961). -/
def v0_230 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Mem, .Mem, .Tet, .He],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Resh, .Yod],
    [.Het, .Resh, .Shin],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Bet, .Vav, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Ayin, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .Vav]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 114 ∧ verseTotal .Hebrew v0_230 = 8961 := ⟨rfl, rfl⟩

/-- 1 Kings 7:15 (Pym 73, 6068). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Het, .Vav, .Tet],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 73 ∧ verseTotal .Hebrew v0_231 = 6068 := ⟨rfl, rfl⟩

/-- 1 Kings 7:16 (Pym 76, 10632). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Kaf, .Tav, .Resh, .Tav],
    [.Ayin, .Shin, .He],
    [.Lamed, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Qof],
    [.Nun, .Het, .Shin, .Tav],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Mem, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Vav, .Mem, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 76 ∧ verseTotal .Hebrew v0_232 = 10632 := ⟨rfl, rfl⟩

/-- 1 Kings 7:17 (Pym 76, 9388). -/
def v0_233 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Kaf, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Shin, .Bet, .Kaf, .He],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Shin, .Resh, .Shin, .Resh, .Vav, .Tav],
    [.Lamed, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Lamed, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 76 ∧ verseTotal .Hebrew v0_233 = 9388 := ⟨rfl, rfl⟩

/-- 1 Kings 7:18 (Pym 79, 8168). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.He, .Shin, .Bet, .Kaf, .He],
    [.He, .Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 79 ∧ verseTotal .Hebrew v0_234 = 8168 := ⟨rfl, rfl⟩

/-- 1 Kings 7:19 (Pym 41, 4173). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Bet, .Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 41 ∧ verseTotal .Hebrew v0_235 = 4173 := ⟨rfl, rfl⟩

/-- 1 Kings 7:20 (Pym 76, 6731). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Mem, .Lamed, .Ayin, .Mem, .Tav],
    [.He, .Bet, .Tet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Shin, .Bet, .Kaf, .He],
    [.Vav, .He, .Resh, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Tet, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 76 ∧ verseTotal .Hebrew v0_236 = 6731 := ⟨rfl, rfl⟩

/-- 1 Kings 7:21 (Pym 81, 5059). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .MemFinal],
    [.He, .He, .Yod, .Kaf, .Lamed],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Kaf, .Yod, .NunFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Shin, .Mem, .Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Bet, .Ayin, .Zayin]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 81 ∧ verseTotal .Hebrew v0_237 = 5059 := ⟨rfl, rfl⟩

/-- 1 Kings 7:22 (Pym 37, 3365). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Vav, .Tav, .Tav, .MemFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 37 ∧ verseTotal .Hebrew v0_238 = 3365 := ⟨rfl, rfl⟩

/-- 1 Kings 7:23 (Pym 74, 5911). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Mem, .Vav, .Tsadi, .Qof],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Mem, .Shin, .Pe, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Shin, .Pe, .Tav, .Vav],
    [.Ayin, .Gimel, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Het, .Mem, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .Vav],
    [.Vav, .Qof, .Vav, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Yod, .Samekh, .Bet],
    [.Alef, .Tav, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 74 ∧ verseTotal .Hebrew v0_239 = 5911 := ⟨rfl, rfl⟩

/-- 1 Kings 7:24 (Pym 73, 5771). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Ayin, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Shin, .Pe, .Tav, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Samekh, .Bet, .Bet, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Alef, .Mem, .He],
    [.Mem, .Qof, .Pe, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Shin, .Nun, .Yod],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Pe, .Qof, .Ayin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Qof, .Yod, .MemFinal],
    [.Bet, .Yod, .Tsadi, .Qof, .Tav, .Vav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 73 ∧ verseTotal .Hebrew v0_240 = 5771 := ⟨rfl, rfl⟩

/-- 1 Kings 7:25 (Pym 94, 6498). -/
def v0_241 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Qof, .Resh],
    [.Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 94 ∧ verseTotal .Hebrew v0_241 = 6498 := ⟨rfl, rfl⟩

/-- 1 Kings 7:26 (Pym 42, 3861). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Yod, .Vav],
    [.Tet, .Pe, .Het],
    [.Vav, .Shin, .Pe, .Tav, .Vav],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Shin, .Pe, .Tav],
    [.Kaf, .Vav, .Samekh],
    [.Pe, .Resh, .Het],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Bet, .Tav],
    [.Yod, .Kaf, .Yod, .Lamed]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 42 ∧ verseTotal .Hebrew v0_242 = 3861 := ⟨rfl, rfl⟩

/-- 1 Kings 7:27 (Pym 66, 5495). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Het, .Shin, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.He, .Mem, .Kaf, .Vav, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .He],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .Tav, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 66 ∧ verseTotal .Hebrew v0_243 = 5495 := ⟨rfl, rfl⟩

/-- 1 Kings 7:28 (Pym 36, 2495). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.He, .Mem, .Kaf, .Vav, .Nun, .He],
    [.Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.He, .Shin, .Lamed, .Bet, .Yod, .MemFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 36 ∧ verseTotal .Hebrew v0_244 = 2495 := ⟨rfl, rfl⟩

/-- 1 Kings 7:29 (Pym 80, 6666). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Samekh, .Gimel, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.He, .Shin, .Lamed, .Bet, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Bet, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Mem, .Tav, .Het, .Tav],
    [.Lamed, .Alef, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Lamed, .Bet, .Qof, .Resh],
    [.Lamed, .Yod, .Vav, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Mem, .Vav, .Resh, .Dalet]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 80 ∧ verseTotal .Hebrew v0_245 = 6666 := ⟨rfl, rfl⟩

/-- 1 Kings 7:30 (Pym 82, 8391). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Vav, .Pe, .Nun, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Lamed, .Mem, .Kaf, .Vav, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Samekh, .Resh, .Nun, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Pe, .Ayin, .Mem, .Tav, .Yod, .Vav],
    [.Kaf, .Tav, .Pe, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Kaf, .Yod, .Resh],
    [.He, .Kaf, .Tav, .Pe, .Tav],
    [.Yod, .Tsadi, .Qof, .Vav, .Tav],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Yod, .Vav, .Tav]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 82 ∧ verseTotal .Hebrew v0_246 = 8391 := ⟨rfl, rfl⟩

/-- 1 Kings 7:31 (Pym 83, 5620). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod, .He, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Kaf, .Tav, .Resh, .Tav],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Pe, .Yod, .He],
    [.Ayin, .Gimel, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .He],
    [.Mem, .Qof, .Lamed, .Ayin, .Vav, .Tav],
    [.Vav, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Mem, .Resh, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Ayin, .Gimel, .Lamed, .Vav, .Tav]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 83 ∧ verseTotal .Hebrew v0_247 = 5620 := ⟨rfl, rfl⟩

/-- 1 Kings 7:32 (Pym 68, 4152). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Tav, .Het, .Tav],
    [.Lamed, .Mem, .Samekh, .Gimel, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Dalet, .Vav, .Tav],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Kaf, .Vav, .Nun, .He],
    [.Vav, .Qof, .Vav, .Mem, .Tav],
    [.He, .Alef, .Vav, .Pe, .NunFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 68 ∧ verseTotal .Hebrew v0_248 = 4152 := ⟨rfl, rfl⟩

/-- 1 Kings 7:33 (Pym 59, 3312). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.He, .Alef, .Vav, .Pe, .Nun, .Yod, .MemFinal],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Vav, .Pe, .NunFinal],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.Yod, .Dalet, .Vav, .Tav, .MemFinal],
    [.Vav, .Gimel, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Shin, .Resh, .Yod, .He, .MemFinal],
    [.He, .Kaf, .Lamed],
    [.Mem, .Vav, .Tsadi, .Qof]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 59 ∧ verseTotal .Hebrew v0_249 = 3312 := ⟨rfl, rfl⟩

/-- 1 Kings 7:34 (Pym 41, 3284). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Kaf, .Tav, .Pe, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Vav, .Tav],
    [.He, .Mem, .Kaf, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Kaf, .Nun, .He],
    [.Kaf, .Tav, .Pe, .Yod, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 41 ∧ verseTotal .Hebrew v0_250 = 3284 := ⟨rfl, rfl⟩

/-- 1 Kings 7:35 (Pym 57, 3137). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Alef, .Shin],
    [.He, .Mem, .Kaf, .Vav, .Nun, .He],
    [.Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He],
    [.Qof, .Vav, .Mem, .He],
    [.Ayin, .Gimel, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Kaf, .Nun, .He],
    [.Yod, .Dalet, .Tav, .Yod, .He],
    [.Vav, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Yod, .He],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 57 ∧ verseTotal .Hebrew v0_251 = 3137 := ⟨rfl, rfl⟩

/-- 1 Kings 7:36 (Pym 59, 5414). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Ayin, .Lamed],
    [.He, .Lamed, .Het, .Tav],
    [.Yod, .Dalet, .Tav, .Yod, .He],
    [.Vav, .Ayin, .Lamed],
    [.Vav, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Yod, .He],
    [.Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Tav, .Mem, .Resh, .Tav],
    [.Kaf, .Mem, .Ayin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Yod, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 59 ∧ verseTotal .Hebrew v0_252 = 5414 := ⟨rfl, rfl⟩

/-- 1 Kings 7:37 (Pym 43, 3347). -/
def v0_253 : VerseOf .Hebrew := [
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Mem, .Vav, .Tsadi, .Qof],
    [.Alef, .Het, .Dalet],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Qof, .Tsadi, .Bet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Kaf, .Lamed, .He, .Nun, .He]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 43 ∧ verseTotal .Hebrew v0_253 = 3347 := ⟨rfl, rfl⟩

/-- 1 Kings 7:38 (Pym 84, 5999). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Kaf, .Yod, .Resh, .Vav, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Bet, .Tav],
    [.Yod, .Kaf, .Yod, .Lamed],
    [.He, .Kaf, .Yod, .Vav, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Kaf, .Yod, .Vav, .Resh],
    [.He, .Alef, .Het, .Dalet],
    [.Kaf, .Yod, .Vav, .Resh],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Kaf, .Vav, .Nun, .He],
    [.He, .Alef, .Het, .Tav],
    [.Lamed, .Ayin, .Shin, .Resh],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 84 ∧ verseTotal .Hebrew v0_254 = 5999 := ⟨rfl, rfl⟩

/-- 1 Kings 7:39 (Pym 82, 7445). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Kaf, .Tav, .PeFinal],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Yod, .Mem, .Nun, .Yod, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 82 ∧ verseTotal .Hebrew v0_255 = 7445 := ⟨rfl, rfl⟩

/-- 1 Kings 7:40 (Pym 79, 6890). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Het, .Yod, .Resh, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 79 ∧ verseTotal .Hebrew v0_256 = 6890 := ⟨rfl, rfl⟩

/-- 1 Kings 7:41 (Pym 80, 9900). -/
def v0_257 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Gimel, .Lamed, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Bet, .Kaf, .Vav, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Gimel, .Lamed, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 80 ∧ verseTotal .Hebrew v0_257 = 9900 := ⟨rfl, rfl⟩

/-- 1 Kings 7:42 (Pym 82, 8682). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Shin, .Tav, .Yod],
    [.He, .Shin, .Bet, .Kaf, .Vav, .Tav],
    [.Shin, .Nun, .Yod],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Resh, .Mem, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Kaf, .He],
    [.He, .Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Samekh, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Gimel, .Lamed, .Tav],
    [.He, .Kaf, .Tav, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 82 ∧ verseTotal .Hebrew v0_258 = 8682 := ⟨rfl, rfl⟩

/-- 1 Kings 7:43 (Pym 32, 3736). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Kaf, .Nun, .Vav, .Tav]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 32 ∧ verseTotal .Hebrew v0_259 = 3736 := ⟨rfl, rfl⟩

/-- 1 Kings 7:44 (Pym 30, 3027). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Tav, .Het, .Tav],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 30 ∧ verseTotal .Hebrew v0_260 = 3027 := ⟨rfl, rfl⟩

/-- 1 Kings 7:45 (Pym 74, 6512). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .He, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Het, .Shin, .Tav],
    [.Mem, .Mem, .Resh, .Tet]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 74 ∧ verseTotal .Hebrew v0_261 = 6512 := ⟨rfl, rfl⟩

/-- 1 Kings 7:46 (Pym 42, 2376). -/
def v0_262 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Kaf, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Tsadi, .Qof, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Mem, .Ayin, .Bet, .He],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Bet, .Yod, .NunFinal],
    [.Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Tsadi, .Resh, .Tav, .NunFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 42 ∧ verseTotal .Hebrew v0_262 = 2376 := ⟨rfl, rfl⟩

/-- 1 Kings 7:47 (Pym 41, 2959). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Mem, .Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Alef],
    [.Nun, .Het, .Qof, .Resh],
    [.Mem, .Shin, .Qof, .Lamed],
    [.He, .Nun, .Het, .Shin, .Tav]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 41 ∧ verseTotal .Hebrew v0_263 = 2959 := ⟨rfl, rfl⟩

/-- 1 Kings 7:48 (Pym 63, 4427). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.He, .Pe, .Nun, .Yod, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 63 ∧ verseTotal .Hebrew v0_264 = 4427 := ⟨rfl, rfl⟩

/-- 1 Kings 7:49 (Pym 64, 4264). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .Vav, .Tav],
    [.Het, .Mem, .Shin],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Vav, .He, .Pe, .Resh, .Het],
    [.Vav, .He, .Nun, .Resh, .Tav],
    [.Vav, .He, .Mem, .Lamed, .Qof, .Het, .Yod, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 64 ∧ verseTotal .Hebrew v0_265 = 4264 := ⟨rfl, rfl⟩

/-- 1 Kings 7:50 (Pym 91, 7962). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Pe, .Vav, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Mem, .Resh, .Vav, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .He, .Kaf, .Pe, .Vav, .Tav],
    [.Vav, .He, .Mem, .Het, .Tav, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Vav, .He, .Pe, .Tav, .Vav, .Tav],
    [.Lamed, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Lamed, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .He, .Yod, .Kaf, .Lamed],
    [.Zayin, .He, .Bet]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 91 ∧ verseTotal .Hebrew v0_266 = 7962 := ⟨rfl, rfl⟩

/-- 1 Kings 7:51 (Pym 92, 7094). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 92 ∧ verseTotal .Hebrew v0_267 = 7094 := ⟨rfl, rfl⟩

/-- 1 Kings 8:1 (Pym 103, 7907). -/
def v0_268 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Qof, .He, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.He, .Yod, .Alef],
    [.Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 103 ∧ verseTotal .Hebrew v0_268 = 7907 := ⟨rfl, rfl⟩

/-- 1 Kings 8:2 (Pym 52, 3025). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Resh, .Het],
    [.He, .Alef, .Tav, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Gimel],
    [.He, .Vav, .Alef],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 52 ∧ verseTotal .Hebrew v0_269 = 3025 := ⟨rfl, rfl⟩

/-- 1 Kings 8:3 (Pym 34, 1899). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 34 ∧ verseTotal .Hebrew v0_270 = 1899 := ⟨rfl, rfl⟩

/-- 1 Kings 8:4 (Pym 64, 3624). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 64 ∧ verseTotal .Hebrew v0_271 = 3624 := ⟨rfl, rfl⟩

/-- 1 Kings 8:5 (Pym 76, 4516). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Vav, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Nun, .Vav],
    [.Mem, .Resh, .Bet]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 76 ∧ verseTotal .Hebrew v0_272 = 4516 := ⟨rfl, rfl⟩

/-- 1 Kings 8:6 (Pym 69, 4514). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Yod, .Resh],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Pe, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 69 ∧ verseTotal .Hebrew v0_273 = 4514 := ⟨rfl, rfl⟩

/-- 1 Kings 8:7 (Pym 61, 2706). -/
def v0_274 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Samekh, .Kaf, .Vav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 61 ∧ verseTotal .Hebrew v0_274 = 2706 := ⟨rfl, rfl⟩

/-- 1 Kings 8:8 (Pym 69, 2956). -/
def v0_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Resh, .Kaf, .Vav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Dalet, .Bet, .Yod, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 69 ∧ verseTotal .Hebrew v0_275 = 2956 := ⟨rfl, rfl⟩

/-- 1 Kings 8:9 (Pym 72, 6097). -/
def v0_276 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Resh, .Qof],
    [.Shin, .Nun, .Yod],
    [.Lamed, .Het, .Vav, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Het],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 72 ∧ verseTotal .Hebrew v0_276 = 6097 := ⟨rfl, rfl⟩

/-- 1 Kings 8:10 (Pym 37, 2244). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 37 ∧ verseTotal .Hebrew v0_277 = 2244 := ⟨rfl, rfl⟩

/-- 1 Kings 8:11 (Pym 51, 2660). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 51 ∧ verseTotal .Hebrew v0_278 = 2660 := ⟨rfl, rfl⟩

/-- 1 Kings 8:12 (Pym 25, 1673). -/
def v0_279 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Bet, .Ayin, .Resh, .Pe, .Lamed]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 25 ∧ verseTotal .Hebrew v0_279 = 1673 := ⟨rfl, rfl⟩

/-- 1 Kings 8:13 (Pym 31, 2094). -/
def v0_280 : VerseOf .Hebrew := [
    [.Bet, .Nun, .He],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Tav],
    [.Zayin, .Bet, .Lamed],
    [.Lamed, .KafFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Shin, .Bet, .Tav, .KafFinal],
    [.Ayin, .Vav, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 31 ∧ verseTotal .Hebrew v0_280 = 2094 := ⟨rfl, rfl⟩

/-- 1 Kings 8:14 (Pym 45, 2931). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Dalet]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 45 ∧ verseTotal .Hebrew v0_281 = 2931 := ⟨rfl, rfl⟩

/-- 1 Kings 8:15 (Pym 52, 2701). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 52 ∧ verseTotal .Hebrew v0_282 = 2701 := ⟨rfl, rfl⟩

/-- 1 Kings 8:16 (Pym 98, 8418). -/
def v0_283 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Bet, .Het, .Resh],
    [.Bet, .Dalet, .Vav, .Dalet],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 98 ∧ verseTotal .Hebrew v0_283 = 8418 := ⟨rfl, rfl⟩

/-- 1 Kings 8:17 (Pym 39, 2085). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 39 ∧ verseTotal .Hebrew v0_284 = 2085 := ⟨rfl, rfl⟩

/-- 1 Kings 8:18 (Pym 60, 3076). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.He, .Tet, .Yod, .Bet, .Tav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 60 ∧ verseTotal .Hebrew v0_285 = 3076 := ⟨rfl, rfl⟩

/-- 1 Kings 8:19 (Pym 47, 2934). -/
def v0_286 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .KafFinal],
    [.He, .Yod, .Tsadi, .Alef],
    [.Mem, .Het, .Lamed, .Tsadi, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 47 ∧ verseTotal .Hebrew v0_286 = 2934 := ⟨rfl, rfl⟩

/-- 1 Kings 8:20 (Pym 83, 5732). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Qof, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .Nun, .He],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 83 ∧ verseTotal .Hebrew v0_287 = 5732 := ⟨rfl, rfl⟩

/-- 1 Kings 8:21 (Pym 61, 5611). -/
def v0_288 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .MemFinal],
    [.Shin, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 61 ∧ verseTotal .Hebrew v0_288 = 5611 := ⟨rfl, rfl⟩

/-- 1 Kings 8:22 (Pym 48, 2648). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 48 ∧ verseTotal .Hebrew v0_289 = 2648 := ⟨rfl, rfl⟩

/-- 1 Kings 8:23 (Pym 86, 4725). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Shin, .Mem, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .He, .Het, .Samekh, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .MemFinal]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 86 ∧ verseTotal .Hebrew v0_290 = 4725 := ⟨rfl, rfl⟩

/-- 1 Kings 8:24 (Pym 54, 4468). -/
def v0_291 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 54 ∧ verseTotal .Hebrew v0_291 = 4468 := ⟨rfl, rfl⟩

/-- 1 Kings 8:25 (Pym 114, 9308). -/
def v0_292 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 114 ∧ verseTotal .Hebrew v0_292 = 9308 := ⟨rfl, rfl⟩

/-- 1 Kings 8:26 (Pym 42, 2716). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Alef, .Mem, .NunFinal],
    [.Nun, .Alef],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 42 ∧ verseTotal .Hebrew v0_293 = 2716 := ⟨rfl, rfl⟩

/-- 1 Kings 8:27 (Pym 66, 3851). -/
def v0_294 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Alef, .Mem, .Nun, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Kaf, .Lamed, .Vav, .KafFinal],
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 66 ∧ verseTotal .Hebrew v0_294 = 3851 := ⟨rfl, rfl⟩

/-- 1 Kings 8:28 (Pym 70, 5272). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Nun, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Nun, .Tav, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.He, .Resh, .Nun, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 70 ∧ verseTotal .Hebrew v0_295 = 5272 := ⟨rfl, rfl⟩

/-- 1 Kings 8:29 (Pym 87, 6558). -/
def v0_296 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Pe, .Tav, .Het, .Vav, .Tav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 87 ∧ verseTotal .Hebrew v0_296 = 6558 := ⟨rfl, rfl⟩

/-- 1 Kings 8:30 (Pym 78, 7681). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Nun, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Vav, .Samekh, .Lamed, .Het, .Tav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 78 ∧ verseTotal .Hebrew v0_297 = 7681 := ⟨rfl, rfl⟩

/-- 1 Kings 8:31 (Pym 54, 3148). -/
def v0_298 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Tet, .Alef],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Bet, .Vav],
    [.Alef, .Lamed, .He],
    [.Lamed, .He, .Alef, .Lamed, .Tav, .Vav],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 54 ∧ verseTotal .Hebrew v0_298 = 3148 := ⟨rfl, rfl⟩

/-- 1 Kings 8:32 (Pym 73, 8394). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Shin, .Pe, .Tet, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .He, .Resh, .Shin, .Yod, .Ayin],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .Tav, .Tav],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Lamed, .He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Tsadi, .Dalet, .Qof, .Tav, .Vav]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 73 ∧ verseTotal .Hebrew v0_299 = 8394 := ⟨rfl, rfl⟩

/-- 1 Kings 8:33 (Pym 74, 4322). -/
def v0_300 : VerseOf .Hebrew := [
    [.Bet, .He, .Nun, .Gimel, .PeFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Vav, .He, .Tav, .Het, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 74 ∧ verseTotal .Hebrew v0_300 = 4322 := ⟨rfl, rfl⟩

/-- 1 Kings 8:34 (Pym 56, 5909). -/
def v0_301 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 56 ∧ verseTotal .Hebrew v0_301 = 5909 := ⟨rfl, rfl⟩

/-- 1 Kings 8:35 (Pym 74, 4239). -/
def v0_302 : VerseOf .Hebrew := [
    [.Bet, .He, .Ayin, .Tsadi, .Resh],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Tet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Vav, .Mem, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Nun, .MemFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 74 ∧ verseTotal .Hebrew v0_302 = 4239 := ⟨rfl, rfl⟩

/-- 1 Kings 8:36 (Pym 93, 8419). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 93 ∧ verseTotal .Hebrew v0_303 = 8419 := ⟨rfl, rfl⟩

/-- 1 Kings 8:37 (Pym 77, 3643). -/
def v0_304 : VerseOf .Hebrew := [
    [.Resh, .Ayin, .Bet],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Dalet, .Pe, .Vav, .NunFinal],
    [.Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Het, .Samekh, .Yod, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Yod, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Ayin, .Resh, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Gimel, .Ayin],
    [.Kaf, .Lamed],
    [.Mem, .Het, .Lamed, .He]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 77 ∧ verseTotal .Hebrew v0_304 = 3643 := ⟨rfl, rfl⟩

/-- 1 Kings 8:38 (Pym 72, 5162). -/
def v0_305 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Tav, .Pe, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Tav, .Het, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Gimel, .Ayin],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 72 ∧ verseTotal .Hebrew v0_305 = 5162 := ⟨rfl, rfl⟩

/-- 1 Kings 8:39 (Pym 86, 8241). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Nun, .Tav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Dalet, .MemFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 86 ∧ verseTotal .Hebrew v0_306 = 8241 := ⟨rfl, rfl⟩

/-- 1 Kings 8:40 (Pym 49, 3346). -/
def v0_307 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Alef, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 49 ∧ verseTotal .Hebrew v0_307 = 3346 := ⟨rfl, rfl⟩

/-- 1 Kings 8:41 (Pym 46, 2829). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Mem, .KafFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 46 ∧ verseTotal .Hebrew v0_308 = 2829 := ⟨rfl, rfl⟩

/-- 1 Kings 8:42 (Pym 58, 3294). -/
def v0_309 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Alef],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 58 ∧ verseTotal .Hebrew v0_309 = 3294 := ⟨rfl, rfl⟩

/-- 1 Kings 8:43 (Pym 115, 10136). -/
def v0_310 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Nun, .Kaf, .Resh, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav, .KafFinal],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Nun, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 115 ∧ verseTotal .Hebrew v0_310 = 10136 := ⟨rfl, rfl⟩

/-- 1 Kings 8:44 (Pym 77, 6055). -/
def v0_311 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Bet, .He],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .KafFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 77 ∧ verseTotal .Hebrew v0_311 = 6055 := ⟨rfl, rfl⟩

/-- 1 Kings 8:45 (Pym 35, 5122). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .MemFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 35 ∧ verseTotal .Hebrew v0_312 = 5122 := ⟨rfl, rfl⟩

/-- 1 Kings 8:46 (Pym 78, 4170). -/
def v0_313 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Het, .Tet, .Alef],
    [.Vav, .Alef, .Nun, .Pe, .Tav],
    [.Bet, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Shin, .Bet, .Vav, .MemFinal],
    [.Shin, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Alef, .Vav, .Yod, .Bet],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Alef, .Vav],
    [.Qof, .Resh, .Vav, .Bet, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 78 ∧ verseTotal .Hebrew v0_313 = 4170 := ⟨rfl, rfl⟩

/-- 1 Kings 8:47 (Pym 69, 4598). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Vav, .He, .Tav, .Het, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Nun, .Vav],
    [.Vav, .He, .Ayin, .Vav, .Yod, .Nun, .Vav],
    [.Resh, .Shin, .Ayin, .Nun, .Vav]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 69 ∧ verseTotal .Hebrew v0_314 = 4598 := ⟨rfl, rfl⟩

/-- 1 Kings 8:48 (Pym 100, 8820). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh, .Tav],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .KafFinal]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 100 ∧ verseTotal .Hebrew v0_315 = 8820 := ⟨rfl, rfl⟩

/-- 1 Kings 8:49 (Pym 43, 5960). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .Tav, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Pe, .Tet, .MemFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 43 ∧ verseTotal .Hebrew v0_316 = 5960 := ⟨rfl, rfl⟩

/-- 1 Kings 8:50 (Pym 63, 4860). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Lamed, .Het, .Tav],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Pe, .Shin, .Ayin, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Resh, .Het, .Mem, .Vav, .MemFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 63 ∧ verseTotal .Hebrew v0_317 = 4860 := ⟨rfl, rfl⟩

/-- 1 Kings 8:51 (Pym 39, 3078). -/
def v0_318 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Kaf, .Vav, .Resh],
    [.He, .Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 39 ∧ verseTotal .Hebrew v0_318 = 3078 := ⟨rfl, rfl⟩

/-- 1 Kings 8:52 (Pym 60, 5036). -/
def v0_319 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Pe, .Tav, .Het, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Het, .Nun, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Nun, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Qof, .Resh, .Alef, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 60 ∧ verseTotal .Hebrew v0_319 = 5036 := ⟨rfl, rfl⟩

/-- 1 Kings 8:53 (Pym 75, 4695). -/
def v0_320 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Bet, .Dalet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 75 ∧ verseTotal .Hebrew v0_320 = 4695 := ⟨rfl, rfl⟩

/-- 1 Kings 8:54 (Pym 85, 5976). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Pe, .Lamed, .He],
    [.Vav, .He, .Tav, .Het, .Nun, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Qof, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Kaf, .Pe, .Yod, .Vav],
    [.Pe, .Resh, .Shin, .Vav, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 85 ∧ verseTotal .Hebrew v0_321 = 5976 := ⟨rfl, rfl⟩

/-- 1 Kings 8:55 (Pym 33, 1945). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 33 ∧ verseTotal .Hebrew v0_322 = 1945 := ⟨rfl, rfl⟩

/-- 1 Kings 8:56 (Pym 75, 4712). -/
def v0_323 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Nun, .Vav, .Het, .He],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Vav],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 75 ∧ verseTotal .Hebrew v0_323 = 4712 := ⟨rfl, rfl⟩

/-- 1 Kings 8:57 (Pym 48, 2027). -/
def v0_324 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Tet, .Shin, .Nun, .Vav]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 48 ∧ verseTotal .Hebrew v0_324 = 2027 := ⟨rfl, rfl⟩

/-- 1 Kings 8:58 (Pym 63, 4540). -/
def v0_325 : VerseOf .Hebrew := [
    [.Lamed, .He, .Tet, .Vav, .Tav],
    [.Lamed, .Bet, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 63 ∧ verseTotal .Hebrew v0_325 = 4540 := ⟨rfl, rfl⟩

/-- 1 Kings 8:59 (Pym 93, 5332). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Het, .Nun, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 93 ∧ verseTotal .Hebrew v0_326 = 5332 := ⟨rfl, rfl⟩

/-- 1 Kings 8:60 (Pym 37, 1430). -/
def v0_327 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 37 ∧ verseTotal .Hebrew v0_327 = 1430 := ⟨rfl, rfl⟩

/-- 1 Kings 8:61 (Pym 51, 2555). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Het, .Qof, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 51 ∧ verseTotal .Hebrew v0_328 = 2555 := ⟨rfl, rfl⟩

/-- 1 Kings 8:62 (Pym 32, 1094). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 32 ∧ verseTotal .Hebrew v0_329 = 1094 := ⟨rfl, rfl⟩

/-- 1 Kings 8:63 (Pym 93, 5887). -/
def v0_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Zayin, .Bet, .Het],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Yod, .Het, .Nun, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 93 ∧ verseTotal .Hebrew v0_330 = 5887 := ⟨rfl, rfl⟩

/-- 1 Kings 8:64 (Pym 129, 9185). -/
def v0_331 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Qof, .Dalet, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tav, .Vav, .KafFinal],
    [.He, .Het, .Tsadi, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .Yod],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Tet, .NunFinal],
    [.Mem, .He, .Kaf, .Yod, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Lamed, .Bet, .Yod],
    [.He, .Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 129 ∧ verseTotal .Hebrew v0_331 = 9185 := ⟨rfl, rfl⟩

/-- 1 Kings 8:65 (Pym 98, 6583). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Gimel],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Qof, .He, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 98 ∧ verseTotal .Hebrew v0_332 = 6583 := ⟨rfl, rfl⟩

/-- 1 Kings 8:66 (Pym 91, 4621). -/
def v0_333 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Vav, .Tet, .Vav, .Bet, .Yod],
    [.Lamed, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 91 ∧ verseTotal .Hebrew v0_333 = 4621 := ⟨rfl, rfl⟩

/-- 1 Kings 9:1 (Pym 60, 5848). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Shin, .Qof],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 60 ∧ verseTotal .Hebrew v0_334 = 5848 := ⟨rfl, rfl⟩

/-- 1 Kings 9:2 (Pym 36, 2366). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Nun, .Yod, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 36 ∧ verseTotal .Hebrew v0_335 = 2366 := ⟨rfl, rfl⟩

/-- 1 Kings 9:3 (Pym 105, 9963). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Pe, .Lamed, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Nun, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Het, .Nun, .Nun, .Tav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Tav, .He],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Shin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 105 ∧ verseTotal .Hebrew v0_336 = 9963 := ⟨rfl, rfl⟩

/-- 1 Kings 9:4 (Pym 68, 6106). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Vav, .Bet, .Yod, .Shin, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Het, .Qof, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Tav, .Shin, .Mem, .Resh]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 68 ∧ verseTotal .Hebrew v0_337 = 6106 := ⟨rfl, rfl⟩

/-- 1 Kings 9:5 (Pym 72, 5743). -/
def v0_338 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 72 ∧ verseTotal .Hebrew v0_338 = 5743 := ⟨rfl, rfl⟩

/-- 1 Kings 9:6 (Pym 88, 8191). -/
def v0_339 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Bet],
    [.Tav, .Shin, .Bet, .Vav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Het, .Qof, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 88 ∧ verseTotal .Hebrew v0_339 = 8191 := ⟨rfl, rfl⟩

/-- 1 Kings 9:7 (Pym 92, 8132). -/
def v0_340 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Shin, .Tav, .Yod],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 92 ∧ verseTotal .Hebrew v0_340 = 8132 := ⟨rfl, rfl⟩

/-- 1 Kings 9:8 (Pym 68, 4073). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Shin, .Resh, .Qof],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 68 ∧ verseTotal .Hebrew v0_341 = 4073 := ⟨rfl, rfl⟩

/-- 1 Kings 9:9 (Pym 110, 6559). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 110 ∧ verseTotal .Hebrew v0_342 = 6559 := ⟨rfl, rfl⟩

/-- 1 Kings 9:10 (Pym 55, 5145). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 55 ∧ verseTotal .Hebrew v0_343 = 5145 := ⟨rfl, rfl⟩

/-- 1 Kings 9:11 (Pym 85, 5714). -/
def v0_344 : VerseOf .Hebrew := [
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tsadi, .Yod],
    [.Bet, .Resh, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Bet, .Zayin, .He, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Het, .Yod, .Resh, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Lamed, .Yod, .Lamed]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 85 ∧ verseTotal .Hebrew v0_344 = 5714 := ⟨rfl, rfl⟩

/-- 1 Kings 9:12 (Pym 48, 4171). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Tsadi, .Resh],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Resh, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 48 ∧ verseTotal .Hebrew v0_345 = 4171 := ⟨rfl, rfl⟩

/-- 1 Kings 9:13 (Pym 52, 2976). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 52 ∧ verseTotal .Hebrew v0_346 = 2976 := ⟨rfl, rfl⟩

/-- 1 Kings 9:14 (Pym 28, 1658). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 28 ∧ verseTotal .Hebrew v0_347 = 1658 := ⟨rfl, rfl⟩

/-- 1 Kings 9:15 (Pym 85, 7280). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Samekh],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Zayin, .Resh]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 85 ∧ verseTotal .Hebrew v0_348 = 7280 := ⟨rfl, rfl⟩

/-- 1 Kings 9:16 (Pym 75, 6307). -/
def v0_349 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Resh, .Gimel],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tav, .Vav],
    [.Alef, .Shin, .Tav],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 75 ∧ verseTotal .Hebrew v0_349 = 6307 := ⟨rfl, rfl⟩

/-- 1 Kings 9:17 (Pym 27, 2995). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Gimel, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Het, .Resh, .NunFinal],
    [.Tav, .Het, .Tav, .Vav, .NunFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 27 ∧ verseTotal .Hebrew v0_350 = 2995 := ⟨rfl, rfl⟩

/-- 1 Kings 9:18 (Pym 22, 2497). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.Tav, .Mem, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 22 ∧ verseTotal .Hebrew v0_351 = 2497 := ⟨rfl, rfl⟩

/-- 1 Kings 9:19 (Pym 96, 8967). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Shin, .Qof],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Qof],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Shin, .Lamed, .Tav, .Vav]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 96 ∧ verseTotal .Hebrew v0_352 = 8967 := ⟨rfl, rfl⟩

/-- 1 Kings 9:20 (Pym 54, 3250). -/
def v0_353 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Vav, .Tav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Het, .Tav, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Mem, .He]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 54 ∧ verseTotal .Hebrew v0_353 = 3250 := ⟨rfl, rfl⟩

/-- 1 Kings 9:21 (Pym 70, 4244). -/
def v0_354 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Mem, .Samekh],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 70 ∧ verseTotal .Hebrew v0_354 = 4244 := ⟨rfl, rfl⟩

/-- 1 Kings 9:22 (Pym 67, 4813). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Bet, .Dalet],
    [.Kaf, .Yod],
    [.He, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 67 ∧ verseTotal .Hebrew v0_355 = 4813 := ⟨rfl, rfl⟩

/-- 1 Kings 9:23 (Pym 60, 3943). -/
def v0_356 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Shin, .Resh, .Yod],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.He, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.He, .Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 60 ∧ verseTotal .Hebrew v0_356 = 3943 := ⟨rfl, rfl⟩

/-- 1 Kings 9:24 (Pym 45, 3206). -/
def v0_357 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Ayin, .Lamed, .Tav, .He],
    [.Mem, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Lamed, .He],
    [.Alef, .Zayin],
    [.Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Alef]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 45 ∧ verseTotal .Hebrew v0_357 = 3206 := ⟨rfl, rfl⟩

/-- 1 Kings 9:25 (Pym 79, 6054). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Tet, .Yod, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 79 ∧ verseTotal .Hebrew v0_358 = 6054 := ⟨rfl, rfl⟩

/-- 1 Kings 9:26 (Pym 51, 4104). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Ayin, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 51 ∧ verseTotal .Hebrew v0_359 = 4104 := ⟨rfl, rfl⟩

/-- 1 Kings 9:27 (Pym 46, 2716). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Bet, .Alef, .Nun, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.He, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 46 ∧ verseTotal .Hebrew v0_360 = 2716 := ⟨rfl, rfl⟩

/-- 1 Kings 9:28 (Pym 54, 2963). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Vav, .Pe, .Yod, .Resh, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 54 ∧ verseTotal .Hebrew v0_361 = 2963 := ⟨rfl, rfl⟩

/-- 1 Kings 10:1 (Pym 43, 4576). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Lamed, .Nun, .Samekh, .Tav, .Vav],
    [.Bet, .Het, .Yod, .Dalet, .Vav, .Tav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 43 ∧ verseTotal .Hebrew v0_362 = 4576 := ⟨rfl, rfl⟩

/-- 1 Kings 10:2 (Pym 88, 5273). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Het, .Yod, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .He]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 88 ∧ verseTotal .Hebrew v0_363 = 5273 := ⟨rfl, rfl⟩

/-- 1 Kings 10:3 (Pym 48, 2326). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Ayin, .Lamed, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 48 ∧ verseTotal .Hebrew v0_364 = 2326 := ⟨rfl, rfl⟩

/-- 1 Kings 10:4 (Pym 34, 3675). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 34 ∧ verseTotal .Hebrew v0_365 = 3675 := ⟨rfl, rfl⟩

/-- 1 Kings 10:5 (Pym 77, 4862). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Kaf, .Lamed],
    [.Shin, .Lamed, .Het, .Nun, .Vav],
    [.Vav, .Mem, .Vav, .Shin, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Mem, .Dalet],
    [.Mem, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Mem, .Lamed, .Bet, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Shin, .Qof, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .He],
    [.Ayin, .Vav, .Dalet],
    [.Resh, .Vav, .Het]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 77 ∧ verseTotal .Hebrew v0_366 = 4862 := ⟨rfl, rfl⟩

/-- 1 Kings 10:6 (Pym 49, 3999). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .Tsadi, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 49 ∧ verseTotal .Hebrew v0_367 = 3999 := ⟨rfl, rfl⟩

/-- 1 Kings 10:7 (Pym 79, 5316). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Nun, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Tav, .Yod],
    [.Vav, .Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Yod],
    [.He, .Het, .Tsadi, .Yod],
    [.He, .Vav, .Samekh, .Pe, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Tet, .Vav, .Bet],
    [.Alef, .Lamed],
    [.He, .Shin, .Mem, .Vav, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .Yod]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 79 ∧ verseTotal .Hebrew v0_368 = 5316 := ⟨rfl, rfl⟩

/-- 1 Kings 10:8 (Pym 49, 3712). -/
def v0_369 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.He, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .KafFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 49 ∧ verseTotal .Hebrew v0_369 = 3712 := ⟨rfl, rfl⟩

/-- 1 Kings 10:9 (Pym 82, 6112). -/
def v0_370 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .KafFinal],
    [.Lamed, .Tav, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .He, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .KafFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 82 ∧ verseTotal .Hebrew v0_370 = 6112 := ⟨rfl, rfl⟩

/-- 1 Kings 10:10 (Pym 84, 5950). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Vav, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Kaf, .Bet, .Shin, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 84 ∧ verseTotal .Hebrew v0_371 = 5950 := ⟨rfl, rfl⟩

/-- 1 Kings 10:11 (Pym 58, 2845). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Zayin, .He, .Bet],
    [.Mem, .Alef, .Vav, .Pe, .Yod, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Mem, .Alef, .Pe, .Yod, .Resh],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Lamed, .Mem, .Gimel, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 58 ∧ verseTotal .Hebrew v0_372 = 2845 := ⟨rfl, rfl⟩

/-- 1 Kings 10:12 (Pym 89, 4609). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Alef, .Lamed, .Mem, .Gimel, .Yod, .MemFinal],
    [.Mem, .Samekh, .Ayin, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Kaf, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Lamed, .Mem, .Gimel, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Resh, .Alef, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 89 ∧ verseTotal .Hebrew v0_373 = 4609 := ⟨rfl, rfl⟩

/-- 1 Kings 10:13 (Pym 80, 6317). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Pe, .Tsadi, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Kaf, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Pe, .NunFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Resh, .Tsadi, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 80 ∧ verseTotal .Hebrew v0_374 = 6317 := ⟨rfl, rfl⟩

/-- 1 Kings 10:14 (Pym 48, 4752). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Shin, .Qof, .Lamed],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 48 ∧ verseTotal .Hebrew v0_375 = 4752 := ⟨rfl, rfl⟩

/-- 1 Kings 10:15 (Pym 44, 2940). -/
def v0_376 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Alef, .Nun, .Shin, .Yod],
    [.He, .Tav, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Samekh, .Het, .Resh],
    [.He, .Resh, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Pe, .Het, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 44 ∧ verseTotal .Hebrew v0_376 = 2940 := ⟨rfl, rfl⟩

/-- 1 Kings 10:16 (Pym 50, 3669). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Tsadi, .Nun, .He],
    [.Zayin, .He, .Bet],
    [.Shin, .Het, .Vav, .Tet],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Nun, .He],
    [.He, .Alef, .Het, .Tav]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 50 ∧ verseTotal .Hebrew v0_377 = 3669 := ⟨rfl, rfl⟩

/-- 1 Kings 10:17 (Pym 66, 4910). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Mem, .Gimel, .Nun, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Shin, .Het, .Vav, .Tet],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Mem, .Nun, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .NunFinal],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 66 ∧ verseTotal .Hebrew v0_378 = 4910 := ⟨rfl, rfl⟩

/-- 1 Kings 10:18 (Pym 30, 1299). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Samekh, .Alef],
    [.Shin, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Tsadi, .Pe, .He, .Vav],
    [.Zayin, .He, .Bet],
    [.Mem, .Vav, .Pe, .Zayin]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 30 ∧ verseTotal .Hebrew v0_379 = 1299 := ⟨rfl, rfl⟩

/-- 1 Kings 10:19 (Pym 72, 5438). -/
def v0_380 : VerseOf .Hebrew := [
    [.Shin, .Shin],
    [.Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Kaf, .Samekh, .He],
    [.Vav, .Resh, .Alef, .Shin],
    [.Ayin, .Gimel, .Lamed],
    [.Lamed, .Kaf, .Samekh, .He],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Tav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Lamed],
    [.He, .Yod, .Dalet, .Vav, .Tav]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 72 ∧ verseTotal .Hebrew v0_380 = 5438 := ⟨rfl, rfl⟩

/-- 1 Kings 10:20 (Pym 54, 4244). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Resh, .Yod, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Shin],
    [.He, .Mem, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 54 ∧ verseTotal .Hebrew v0_381 = 4244 := ⟨rfl, rfl⟩

/-- 1 Kings 10:21 (Pym 72, 3450). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Shin, .Qof, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Resh],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Samekh, .Gimel, .Vav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Nun, .Het, .Shin, .Bet],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Mem, .Alef, .Vav, .Mem, .He]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 72 ∧ verseTotal .Hebrew v0_382 = 3450 := ⟨rfl, rfl⟩

/-- 1 Kings 10:22 (Pym 77, 7111). -/
def v0_383 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Lamed, .Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Nun, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Nun, .Shin, .Alef, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Shin, .Nun, .He, .Bet, .Yod, .MemFinal],
    [.Vav, .Qof, .Pe, .Yod, .MemFinal],
    [.Vav, .Tav, .Kaf, .Yod, .Yod, .MemFinal]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 77 ∧ verseTotal .Hebrew v0_383 = 7111 := ⟨rfl, rfl⟩

/-- 1 Kings 10:23 (Pym 34, 1718). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Mem, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Het, .Kaf, .Mem, .He]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 34 ∧ verseTotal .Hebrew v0_384 = 1718 := ⟨rfl, rfl⟩

/-- 1 Kings 10:24 (Pym 48, 4202). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Het, .Kaf, .Mem, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .Vav]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 48 ∧ verseTotal .Hebrew v0_385 = 4202 := ⟨rfl, rfl⟩

/-- 1 Kings 10:25 (Pym 67, 4334). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Mem, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Nun, .Het, .Tav, .Vav],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Nun, .Shin, .Qof],
    [.Vav, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 67 ∧ verseTotal .Hebrew v0_386 = 4334 := ⟨rfl, rfl⟩

/-- 1 Kings 10:26 (Pym 82, 5655). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 82 ∧ verseTotal .Hebrew v0_387 = 5655 := ⟨rfl, rfl⟩

/-- 1 Kings 10:27 (Pym 56, 4668). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Shin, .Qof, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Pe, .Lamed, .He],
    [.Lamed, .Resh, .Bet]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 56 ∧ verseTotal .Hebrew v0_388 = 4668 := ⟨rfl, rfl⟩

/-- 1 Kings 10:28 (Pym 51, 2715). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Qof, .Vav, .He],
    [.Samekh, .Het, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Mem, .Qof, .Vav, .He],
    [.Bet, .Mem, .Het, .Yod, .Resh]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 51 ∧ verseTotal .Hebrew v0_389 = 2715 := ⟨rfl, rfl⟩

/-- 1 Kings 10:29 (Pym 76, 4747). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed, .He],
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Mem, .Resh, .Kaf, .Bet, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Bet, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 76 ∧ verseTotal .Hebrew v0_390 = 4747 := ⟨rfl, rfl⟩

/-- 1 Kings 11:1 (Pym 62, 6210). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .He, .Bet],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Vav, .Alef, .Bet, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Nun, .Yod, .Vav, .Tav],
    [.Alef, .Dalet, .Mem, .Yod, .Tav],
    [.Tsadi, .Dalet, .Nun, .Yod, .Tav],
    [.Het, .Tav, .Yod, .Tav]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 62 ∧ verseTotal .Hebrew v0_391 = 6210 := ⟨rfl, rfl⟩

/-- 1 Kings 11:2 (Pym 86, 3678). -/
def v0_392 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef, .Vav],
    [.Bet, .He, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Kaf, .NunFinal],
    [.Yod, .Tet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Bet, .He, .MemFinal],
    [.Dalet, .Bet, .Qof],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Alef, .He, .Bet, .He]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 86 ∧ verseTotal .Hebrew v0_392 = 3678 := ⟨rfl, rfl⟩

/-- 1 Kings 11:3 (Pym 48, 4574). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Resh, .Vav, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Pe, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Tet, .Vav],
    [.Nun, .Shin, .Yod, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 48 ∧ verseTotal .Hebrew v0_393 = 4574 := ⟨rfl, rfl⟩

/-- 1 Kings 11:4 (Pym 78, 3606). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Zayin, .Qof, .Nun, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Nun, .Shin, .Yod, .Vav],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Kaf, .Lamed, .Bet, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 78 ∧ verseTotal .Hebrew v0_394 = 3606 := ⟨rfl, rfl⟩

/-- 1 Kings 11:5 (Pym 43, 3325). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.Ayin, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 43 ∧ verseTotal .Hebrew v0_395 = 3325 := ⟨rfl, rfl⟩

/-- 1 Kings 11:6 (Pym 42, 1610). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Shin, .Lamed, .Mem, .He],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 42 ∧ verseTotal .Hebrew v0_396 = 1610 := ⟨rfl, rfl⟩

/-- 1 Kings 11:7 (Pym 57, 3810). -/
def v0_397 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Bet, .Nun, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Mem, .He],
    [.Lamed, .Kaf, .Mem, .Vav, .Shin],
    [.Shin, .Qof, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .KafFinal],
    [.Shin, .Qof, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 57 ∧ verseTotal .Hebrew v0_397 = 3810 := ⟨rfl, rfl⟩

/-- 1 Kings 11:8 (Pym 41, 2953). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Vav],
    [.He, .Nun, .Kaf, .Resh, .Yod, .Vav, .Tav],
    [.Mem, .Qof, .Tet, .Yod, .Resh, .Vav, .Tav],
    [.Vav, .Mem, .Zayin, .Bet, .Het, .Vav, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .NunFinal]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 41 ∧ verseTotal .Hebrew v0_398 = 2953 := ⟨rfl, rfl⟩

/-- 1 Kings 11:9 (Pym 54, 2395). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Nun, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Lamed, .Mem, .He],
    [.Kaf, .Yod],
    [.Nun, .Tet, .He],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 54 ∧ verseTotal .Hebrew v0_399 = 2395 := ⟨rfl, rfl⟩
