/-!
# The Tapestry — Tanakh 39-2Chr, part 3 of 3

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


/-- 2 Chronicles 36:2 (Pym 45, 3480). -/
def v2_0 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Yod, .Vav, .Alef, .Het, .Zayin],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 45 ∧ verseTotal .Hebrew v2_0 = 3480 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:3 (Pym 49, 3194). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Yod, .Resh, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Nun, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .He],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 49 ∧ verseTotal .Hebrew v2_1 = 3194 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:4 (Pym 86, 4024). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .Alef, .Het, .Zayin],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Qof, .Het],
    [.Nun, .Kaf, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .He, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 86 ∧ verseTotal .Hebrew v2_2 = 4024 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:5 (Pym 68, 4564). -/
def v2_3 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 68 ∧ verseTotal .Hebrew v2_3 = 4564 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:6 (Pym 46, 2006). -/
def v2_4 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Yod, .Kaf, .Vav],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 46 ∧ verseTotal .Hebrew v2_4 = 2006 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:7 (Pym 44, 1664). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Yod, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Lamed, .Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .He, .Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Bet, .Bet, .Lamed]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 44 ∧ verseTotal .Hebrew v2_5 = 1664 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:8 (Pym 87, 5880). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Bet, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .He, .Nun, .Mem, .Tsadi, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 87 ∧ verseTotal .Hebrew v2_6 = 5880 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:9 (Pym 68, 4648). -/
def v2_7 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 68 ∧ verseTotal .Hebrew v2_7 = 4648 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:10 (Pym 84, 4958). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tav, .Shin, .Vav, .Bet, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Bet, .Bet, .Lamed, .He],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 84 ∧ verseTotal .Hebrew v2_8 = 4958 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:11 (Pym 46, 3778). -/
def v2_9 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Tav],
    [.Shin, .Nun, .He],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav],
    [.Vav, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 46 ∧ verseTotal .Hebrew v2_9 = 3778 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:12 (Pym 50, 1807). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Nun, .Ayin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 50 ∧ verseTotal .Hebrew v2_10 = 1807 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:13 (Pym 74, 4543). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Resh, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Vav],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Pe, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .TsadiFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Mem, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 74 ∧ verseTotal .Hebrew v2_11 = 4543 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:14 (Pym 72, 4814). -/
def v2_12 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Resh, .Bet, .Vav],
    [.Lamed, .Mem, .Ayin, .Vav, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Tav, .Ayin, .Bet, .Vav, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet, .Mem, .Alef, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 72 ∧ verseTotal .Hebrew v2_12 = 4814 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:15 (Pym 61, 2485). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Het],
    [.Kaf, .Yod],
    [.Het, .Mem, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .Nun, .Vav]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 61 ∧ verseTotal .Hebrew v2_13 = 2485 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:16 (Pym 75, 3481). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Lamed, .Ayin, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Vav, .Zayin, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .Vav],
    [.Vav, .Mem, .Tav, .Ayin, .Tav, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Bet, .Alef, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Het, .Mem, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Pe, .Alef]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 75 ∧ verseTotal .Hebrew v2_14 = 3481 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:17 (Pym 80, 4981). -/
def v2_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Shin, .Dalet, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Bet, .Het, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Qof, .Dalet, .Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Het, .Mem, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Bet, .Tav, .Vav, .Lamed, .He],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Yod, .Shin, .Shin],
    [.He, .Kaf, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 80 ∧ verseTotal .Hebrew v2_15 = 4981 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:18 (Pym 66, 3499). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Tet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.He, .Kaf, .Lamed],
    [.He, .Bet, .Yod, .Alef],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 66 ∧ verseTotal .Hebrew v2_16 = 3499 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:19 (Pym 71, 6142). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Tav, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Het, .Vav, .Mem, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Resh, .Mem, .Nun, .Vav, .Tav, .Yod, .He],
    [.Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Het, .Mem, .Dalet, .Yod, .He],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 71 ∧ verseTotal .Hebrew v2_17 = 6142 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:20 (Pym 53, 2668). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Lamed],
    [.He, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Pe, .Resh, .Samekh]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 53 ∧ verseTotal .Hebrew v2_18 = 2668 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:21 (Pym 68, 6142). -/
def v2_19 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Ayin, .Dalet],
    [.Resh, .Tsadi, .Tav, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Tav, .Vav, .Tav, .Yod, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.He, .Shin, .Mem, .He],
    [.Shin, .Bet, .Tav, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 68 ∧ verseTotal .Hebrew v2_19 = 6142 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:22 (Pym 92, 6878). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Vav, .Resh, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Resh, .Samekh],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Kaf, .Vav, .Resh, .Shin],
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
theorem v2_20_pair : verseCount .Hebrew v2_20 = 92 ∧ verseTotal .Hebrew v2_20 = 6878 := ⟨rfl, rfl⟩

/-- 2 Chronicles 36:23 (Pym 108, 6108). -/
def v2_21 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Vav, .Resh, .Shin],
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
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 108 ∧ verseTotal .Hebrew v2_21 = 6108 := ⟨rfl, rfl⟩
