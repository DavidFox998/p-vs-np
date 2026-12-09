/-!
# The Tapestry — Tanakh 08-1Sam, part 3 of 3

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


/-- 1 Samuel 31:3 (Pym 53, 3030). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Bet, .Dalet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.He, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Vav, .Yod, .Het, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Mem, .He, .Mem, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 53 ∧ verseTotal .Hebrew v2_0 = 3030 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:4 (Pym 107, 5604). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Vav, .Dalet, .Qof, .Resh, .Nun, .Yod],
    [.Bet, .He],
    [.Pe, .NunFinal],
    [.Yod, .Bet, .Vav, .Alef, .Vav],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Dalet, .Qof, .Resh, .Nun, .Yod],
    [.Vav, .He, .Tav, .Ayin, .Lamed, .Lamed, .Vav],
    [.Bet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 107 ∧ verseTotal .Hebrew v2_1 = 5604 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:5 (Pym 41, 2510). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Het, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 41 ∧ verseTotal .Hebrew v2_2 = 2510 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:6 (Pym 46, 2883). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 46 ∧ verseTotal .Hebrew v2_3 = 2883 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:7 (Pym 104, 7331). -/
def v2_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Ayin, .Mem, .Qof],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Mem, .Tav, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He, .NunFinal]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 104 ∧ verseTotal .Hebrew v2_4 = 7331 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:8 (Pym 68, 5470). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Pe, .Shin, .Tet],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.He, .Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 68 ∧ verseTotal .Hebrew v2_5 = 5470 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:9 (Pym 64, 5708). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Pe, .Shin, .Yod, .Tet, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Bet, .Shin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 64 ∧ verseTotal .Hebrew v2_6 = 5708 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:10 (Pym 42, 5243). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Vav, .Yod, .Tav, .Vav],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Het, .Vav, .Mem, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .NunFinal]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 42 ∧ verseTotal .Hebrew v2_7 = 5243 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:11 (Pym 41, 3735). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 41 ∧ verseTotal .Hebrew v2_8 = 3735 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:12 (Pym 82, 5941). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Vav, .Yod, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Mem, .Het, .Vav, .Mem, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Yod, .Bet, .Shin, .He],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 82 ∧ verseTotal .Hebrew v2_9 = 5941 := ⟨rfl, rfl⟩

/-- 1 Samuel 31:13 (Pym 45, 3997). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Shin, .Lamed],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Vav, .Yod, .Tsadi, .Mem, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 45 ∧ verseTotal .Hebrew v2_10 = 3997 := ⟨rfl, rfl⟩
