/-!
# The Tapestry — Tanakh 38-1Chr, part 3 of 3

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


/-- 1 Chronicles 25:6 (Pym 82, 4606). -/
def v2_0 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Bet, .Shin, .Yod, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .PeFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .Mem, .NunFinal]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 82 ∧ verseTotal .Hebrew v2_0 = 4606 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:7 (Pym 53, 2816). -/
def v2_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Mem, .Dalet, .Yod],
    [.Shin, .Yod, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Mem, .Bet, .Yod, .NunFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 53 ∧ verseTotal .Hebrew v2_1 = 2816 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:8 (Pym 41, 3245). -/
def v2_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Kaf, .Qof, .Tet, .NunFinal],
    [.Kaf, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Ayin, .MemFinal],
    [.Tav, .Lamed, .Mem, .Yod, .Dalet]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 41 ∧ verseTotal .Hebrew v2_2 = 3245 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:9 (Pym 54, 2780). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.He, .Shin, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 54 ∧ verseTotal .Hebrew v2_3 = 2780 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:10 (Pym 25, 1947). -/
def v2_4 : VerseOf .Hebrew := [
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 25 ∧ verseTotal .Hebrew v2_4 = 1947 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:11 (Pym 27, 1706). -/
def v2_5 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Lamed, .Yod, .Tsadi, .Resh, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 27 ∧ verseTotal .Hebrew v2_5 = 1706 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:12 (Pym 28, 1963). -/
def v2_6 : VerseOf .Hebrew := [
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Nun, .Tav, .Nun, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 28 ∧ verseTotal .Hebrew v2_6 = 1963 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:13 (Pym 25, 1807). -/
def v2_7 : VerseOf .Hebrew := [
    [.He, .Shin, .Shin, .Yod],
    [.Bet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 25 ∧ verseTotal .Hebrew v2_7 = 1807 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:14 (Pym 27, 2002). -/
def v2_8 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Ayin, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 27 ∧ verseTotal .Hebrew v2_8 = 2002 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:15 (Pym 28, 1885). -/
def v2_9 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 28 ∧ verseTotal .Hebrew v2_9 = 1885 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:16 (Pym 28, 2375). -/
def v2_10 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Mem, .Tav, .Nun, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 28 ∧ verseTotal .Hebrew v2_10 = 2375 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:17 (Pym 26, 2084). -/
def v2_11 : VerseOf .Hebrew := [
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 26 ∧ verseTotal .Hebrew v2_11 = 2084 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:18 (Pym 28, 2727). -/
def v2_12 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 28 ∧ verseTotal .Hebrew v2_12 = 2727 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:19 (Pym 30, 2399). -/
def v2_13 : VerseOf .Hebrew := [
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Shin, .Bet, .Yod, .He],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 30 ∧ verseTotal .Hebrew v2_13 = 2399 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:20 (Pym 29, 2643). -/
def v2_14 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Vav, .Bet, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 29 ∧ verseTotal .Hebrew v2_14 = 2643 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:21 (Pym 31, 2808). -/
def v2_15 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Mem, .Tav, .Tav, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 31 ∧ verseTotal .Hebrew v2_15 = 2808 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:22 (Pym 30, 2708). -/
def v2_16 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 30 ∧ verseTotal .Hebrew v2_16 = 2708 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:23 (Pym 30, 2433). -/
def v2_17 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Nun, .Nun, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 30 ∧ verseTotal .Hebrew v2_17 = 2433 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:24 (Pym 31, 2793). -/
def v2_18 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Yod, .Shin, .Bet, .Qof, .Shin, .He],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 31 ∧ verseTotal .Hebrew v2_18 = 2793 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:25 (Pym 30, 2218). -/
def v2_19 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Nun, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 30 ∧ verseTotal .Hebrew v2_19 = 2218 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:26 (Pym 30, 2960). -/
def v2_20 : VerseOf .Hebrew := [
    [.Lamed, .Tav, .Shin, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .Vav, .Tav, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 30 ∧ verseTotal .Hebrew v2_20 = 2960 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:27 (Pym 28, 2195). -/
def v2_21 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .Yod, .Tav, .He],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 28 ∧ verseTotal .Hebrew v2_21 = 2195 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:28 (Pym 32, 2389). -/
def v2_22 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Tav, .Yod, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 32 ∧ verseTotal .Hebrew v2_22 = 2389 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:29 (Pym 33, 2602). -/
def v2_23 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 33 ∧ verseTotal .Hebrew v2_23 = 2602 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:30 (Pym 35, 2862). -/
def v2_24 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Lamed, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Het, .Zayin, .Yod, .Alef, .Vav, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 35 ∧ verseTotal .Hebrew v2_24 = 2862 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:31 (Pym 38, 3006). -/
def v2_25 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Vav, .Mem, .Mem, .Tav, .Yod],
    [.Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 38 ∧ verseTotal .Hebrew v2_25 = 3006 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:1 (Pym 39, 2729). -/
def v2_26 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Het, .Yod, .MemFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 39 ∧ verseTotal .Hebrew v2_26 = 2729 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:2 (Pym 58, 3027). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.He, .Shin, .Nun, .Yod],
    [.Zayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 58 ∧ verseTotal .Hebrew v2_27 = 3027 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:3 (Pym 35, 1856). -/
def v2_28 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Lamed, .MemFinal],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Yod, .He, .Vav, .Het, .Nun, .NunFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Alef, .Lamed, .Yod, .He, .Vav, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 35 ∧ verseTotal .Hebrew v2_28 = 1856 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:4 (Pym 63, 3719). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Yod, .He, .Vav, .Zayin, .Bet, .Dalet],
    [.He, .Shin, .Nun, .Yod],
    [.Yod, .Vav, .Alef, .Het],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Vav, .Shin, .Kaf, .Resh],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Nun, .Tav, .Nun, .Alef, .Lamed],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 63 ∧ verseTotal .Hebrew v2_29 = 3719 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:5 (Pym 42, 3342). -/
def v2_30 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Shin, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Pe, .Ayin, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 42 ∧ verseTotal .Hebrew v2_30 = 3342 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:6 (Pym 47, 2025). -/
def v2_31 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.He, .Mem, .He]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 47 ∧ verseTotal .Hebrew v2_31 = 2025 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:7 (Pym 49, 1800). -/
def v2_32 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Ayin, .Tav, .Nun, .Yod],
    [.Vav, .Resh, .Pe, .Alef, .Lamed],
    [.Vav, .Ayin, .Vav, .Bet, .Dalet],
    [.Alef, .Lamed, .Zayin, .Bet, .Dalet],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Samekh, .Mem, .Kaf, .Yod, .He, .Vav]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 49 ∧ verseTotal .Hebrew v2_32 = 1800 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:8 (Pym 60, 2249). -/
def v2_33 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Bet, .Kaf, .Het],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 60 ∧ verseTotal .Hebrew v2_33 = 2249 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:9 (Pym 32, 1715). -/
def v2_34 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 32 ∧ verseTotal .Hebrew v2_34 = 1715 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:10 (Pym 53, 3110). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .Samekh, .He],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.He, .Resh, .Alef, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .He, .Vav],
    [.Alef, .Bet, .Yod, .He, .Vav],
    [.Lamed, .Resh, .Alef, .Shin]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 53 ∧ verseTotal .Hebrew v2_35 = 3110 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:11 (Pym 54, 3291). -/
def v2_36 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof, .Yod, .He, .Vav],
    [.He, .Shin, .Nun, .Yod],
    [.Tet, .Bet, .Lamed, .Yod, .He, .Vav],
    [.He, .Shin, .Lamed, .Shin, .Yod],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.He, .Resh, .Bet, .Ayin, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .MemFinal],
    [.Lamed, .Het, .Samekh, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 54 ∧ verseTotal .Hebrew v2_36 = 3291 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:12 (Pym 54, 5036). -/
def v2_37 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Lamed, .He],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh, .Vav, .Tav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 54 ∧ verseTotal .Hebrew v2_37 = 5036 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:13 (Pym 38, 3096). -/
def v2_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Kaf, .Qof, .Tet, .NunFinal],
    [.Kaf, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Shin, .Ayin, .Resh],
    [.Vav, .Shin, .Ayin, .Resh]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 38 ∧ verseTotal .Hebrew v2_38 = 3096 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:14 (Pym 64, 3250). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Lamed, .Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Bet, .Shin, .Kaf, .Lamed],
    [.He, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav],
    [.Tsadi, .Pe, .Vav, .Nun, .He]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 64 ∧ verseTotal .Hebrew v2_39 = 3250 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:15 (Pym 26, 923). -/
def v2_40 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Samekh, .Pe, .Yod, .MemFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 26 ∧ verseTotal .Hebrew v2_40 = 923 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:16 (Pym 46, 4294). -/
def v2_41 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Lamed, .Het, .Samekh, .He],
    [.Lamed, .Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .MemFinal],
    [.Shin, .Ayin, .Resh],
    [.Shin, .Lamed, .Kaf, .Tav],
    [.Bet, .Mem, .Samekh, .Lamed, .He],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Mem, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Mem, .Shin, .Mem, .Resh]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 46 ∧ verseTotal .Hebrew v2_41 = 4294 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:17 (Pym 57, 3087). -/
def v2_42 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Zayin, .Resh, .Het],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Shin, .Shin, .He],
    [.Lamed, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Nun, .Gimel, .Bet, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Lamed, .Alef, .Samekh, .Pe, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 57 ∧ verseTotal .Hebrew v2_42 = 3087 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:18 (Pym 29, 2209). -/
def v2_43 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Resh, .Bet, .Resh],
    [.Lamed, .Mem, .Ayin, .Resh, .Bet],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Lamed, .Mem, .Samekh, .Lamed, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Bet, .Resh]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 29 ∧ verseTotal .Hebrew v2_43 = 2209 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:19 (Pym 33, 2208). -/
def v2_44 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Qof, .Resh, .Het, .Yod],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 33 ∧ verseTotal .Hebrew v2_44 = 2208 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:20 (Pym 40, 2619). -/
def v2_45 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Het, .Yod, .He],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 40 ∧ verseTotal .Hebrew v2_45 = 2619 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:21 (Pym 47, 2776). -/
def v2_46 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Ayin, .Dalet, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Lamed, .Ayin, .Dalet, .NunFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Lamed, .Ayin, .Dalet, .NunFinal],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Yod, .Het, .Yod, .Alef, .Lamed, .Yod]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 47 ∧ verseTotal .Hebrew v2_46 = 2776 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:22 (Pym 35, 1891). -/
def v2_47 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Het, .Yod, .Alef, .Lamed, .Yod],
    [.Zayin, .Tav, .MemFinal],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 35 ∧ verseTotal .Hebrew v2_47 = 1891 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:23 (Pym 26, 1199). -/
def v2_48 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Mem, .Resh, .Mem, .Yod],
    [.Lamed, .Yod, .Tsadi, .He, .Resh, .Yod],
    [.Lamed, .Het, .Bet, .Resh, .Vav, .Nun, .Yod],
    [.Lamed, .Ayin, .Zayin, .Yod, .Alef, .Lamed, .Yod]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 26 ∧ verseTotal .Hebrew v2_48 = 1199 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:24 (Pym 29, 2206). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Shin, .He],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 29 ∧ verseTotal .Hebrew v2_49 = 2206 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:25 (Pym 55, 2588). -/
def v2_50 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Resh, .Het, .Bet, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod],
    [.Bet, .Nun, .Vav],
    [.Vav, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 55 ∧ verseTotal .Hebrew v2_50 = 2588 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:26 (Pym 78, 5873). -/
def v2_51 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Tsadi, .Bet, .Alef]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 78 ∧ verseTotal .Hebrew v2_51 = 5873 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:27 (Pym 34, 2118). -/
def v2_52 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Lamed],
    [.He, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 34 ∧ verseTotal .Hebrew v2_52 = 2118 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:28 (Pym 71, 4256). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .He, .Qof, .Dalet, .Yod, .Shin],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Alef, .He],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Yod, .Shin],
    [.Vav, .Alef, .Bet, .Nun, .Resh],
    [.Bet, .NunFinal],
    [.Nun, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Dalet, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Shin, .Lamed, .Mem, .Yod, .Tav],
    [.Vav, .Alef, .Het, .Yod, .Vav]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 71 ∧ verseTotal .Hebrew v2_53 = 4256 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:29 (Pym 50, 2565). -/
def v2_54 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Tsadi, .He, .Resh, .Yod],
    [.Kaf, .Nun, .Nun, .Yod, .He, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 50 ∧ verseTotal .Hebrew v2_54 = 2565 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:30 (Pym 82, 5066). -/
def v2_55 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Bet, .Resh, .Vav, .Nun, .Yod],
    [.Het, .Shin, .Bet, .Yod, .He, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Ayin, .Resh, .Bet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 82 ∧ verseTotal .Hebrew v2_55 = 5066 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:31 (Pym 86, 5721). -/
def v2_56 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Bet, .Resh, .Vav, .Nun, .Yod],
    [.Yod, .Resh, .Yod, .He],
    [.He, .Resh, .Alef, .Shin],
    [.Lamed, .Het, .Bet, .Resh, .Vav, .Nun, .Yod],
    [.Lamed, .Tav, .Lamed, .Dalet, .Tav, .Yod, .Vav],
    [.Lamed, .Alef, .Bet, .Vav, .Tav],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Nun, .Dalet, .Resh, .Shin, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .He, .MemFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Bet, .Yod, .Ayin, .Zayin, .Yod, .Resh],
    [.Gimel, .Lamed, .Ayin, .Dalet]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 86 ∧ verseTotal .Hebrew v2_56 = 5721 := ⟨rfl, rfl⟩

/-- 1 Chronicles 26:32 (Pym 94, 4337). -/
def v2_57 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Pe, .Qof, .Yod, .Dalet, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .He, .Gimel, .Dalet, .Yod],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 94 ∧ verseTotal .Hebrew v2_57 = 4337 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:1 (Pym 125, 9985). -/
def v2_58 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .He, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Bet, .Alef, .He],
    [.Vav, .He, .Yod, .Tsadi, .Alef, .Tav],
    [.Het, .Dalet, .Shin],
    [.Bet, .Het, .Dalet, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Dalet, .Shin, .Yod],
    [.He, .Shin, .Nun, .He],
    [.He, .Mem, .Het, .Lamed, .Qof, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 125 ∧ verseTotal .Hebrew v2_58 = 9985 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:2 (Pym 61, 4387). -/
def v2_59 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Mem, .Het, .Lamed, .Qof, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Bet, .Dalet, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 61 ∧ verseTotal .Hebrew v2_59 = 4387 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:3 (Pym 34, 3026). -/
def v2_60 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 34 ∧ verseTotal .Hebrew v2_60 = 3026 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:4 (Pym 67, 4377). -/
def v2_61 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav],
    [.He, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Dalet, .Vav, .Dalet, .Yod],
    [.He, .Alef, .Het, .Vav, .Het, .Yod],
    [.Vav, .Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Vav, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.He, .Nun, .Gimel, .Yod, .Dalet],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 67 ∧ verseTotal .Hebrew v2_61 = 4377 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:5 (Pym 65, 4766). -/
def v2_62 : VerseOf .Hebrew := [
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Kaf, .He, .NunFinal],
    [.Resh, .Alef, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 65 ∧ verseTotal .Hebrew v2_62 = 4766 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:6 (Pym 43, 2553). -/
def v2_63 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Gimel, .Bet, .Vav, .Resh],
    [.He, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Mem, .Yod, .Zayin, .Bet, .Dalet],
    [.Bet, .Nun, .Vav]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 43 ∧ verseTotal .Hebrew v2_63 = 2553 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:7 (Pym 65, 3402). -/
def v2_64 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 65 ∧ verseTotal .Hebrew v2_64 = 3402 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:8 (Pym 52, 4279). -/
def v2_65 : VerseOf .Hebrew := [
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.He, .Shin, .Resh],
    [.Shin, .Mem, .He, .Vav, .Tav],
    [.He, .Yod, .Zayin, .Resh, .Het],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 52 ∧ verseTotal .Hebrew v2_65 = 4279 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:9 (Pym 50, 4671). -/
def v2_66 : VerseOf .Hebrew := [
    [.He, .Shin, .Shin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Shin, .Yod],
    [.Ayin, .Yod, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Ayin, .Qof, .Shin],
    [.He, .Tav, .Qof, .Vav, .Ayin, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 50 ∧ verseTotal .Hebrew v2_66 = 4671 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:10 (Pym 58, 3633). -/
def v2_67 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Het, .Lamed, .TsadiFinal],
    [.He, .Pe, .Lamed, .Vav, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 58 ∧ verseTotal .Hebrew v2_67 = 3633 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:11 (Pym 53, 3947). -/
def v2_68 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Samekh, .Bet, .Kaf, .Yod],
    [.He, .Het, .Shin, .Tav, .Yod],
    [.Lamed, .Zayin, .Resh, .Het, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 53 ∧ verseTotal .Hebrew v2_68 = 3947 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:12 (Pym 59, 5064). -/
def v2_69 : VerseOf .Hebrew := [
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.He, .Ayin, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .Yod, .Nun, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 59 ∧ verseTotal .Hebrew v2_69 = 5064 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:13 (Pym 55, 4307). -/
def v2_70 : VerseOf .Hebrew := [
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Mem, .He, .Resh, .Yod],
    [.He, .Nun, .Tet, .Vav, .Pe, .Tav, .Yod],
    [.Lamed, .Zayin, .Resh, .Het, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 55 ∧ verseTotal .Hebrew v2_70 = 4307 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:14 (Pym 64, 6123). -/
def v2_71 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.He, .Het, .Dalet, .Shin],
    [.Bet, .Nun, .Yod, .He],
    [.He, .Pe, .Resh, .Ayin, .Tav, .Vav, .Nun, .Yod],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 64 ∧ verseTotal .Hebrew v2_71 = 6123 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:15 (Pym 61, 5200). -/
def v2_72 : VerseOf .Hebrew := [
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Het, .Dalet, .Shin],
    [.Het, .Lamed, .Dalet, .Yod],
    [.He, .Nun, .Tet, .Vav, .Pe, .Tav, .Yod],
    [.Lamed, .Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Het, .Lamed, .Qof, .Tav, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 61 ∧ verseTotal .Hebrew v2_72 = 5200 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:16 (Pym 54, 3044). -/
def v2_73 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Lamed, .Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 54 ∧ verseTotal .Hebrew v2_73 = 3044 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:17 (Pym 25, 1116). -/
def v2_74 : VerseOf .Hebrew := [
    [.Lamed, .Lamed, .Vav, .Yod],
    [.Het, .Shin, .Bet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Qof, .Mem, .Vav, .Alef, .Lamed],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Tsadi, .Dalet, .Vav, .Qof]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 25 ∧ verseTotal .Hebrew v2_74 = 1116 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:18 (Pym 36, 1528). -/
def v2_75 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed, .Yod, .He, .Vav],
    [.Mem, .Alef, .Het, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Ayin, .Mem, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Yod, .Kaf, .Alef, .Lamed]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 36 ∧ verseTotal .Hebrew v2_75 = 1528 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:19 (Pym 41, 2351). -/
def v2_76 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .He, .Vav],
    [.Lamed, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Alef, .Lamed]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 41 ∧ verseTotal .Hebrew v2_76 = 2351 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:20 (Pym 43, 2009). -/
def v2_77 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Zayin, .Yod, .He, .Vav],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Dalet, .Yod, .He, .Vav]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 43 ∧ verseTotal .Hebrew v2_77 = 2009 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:21 (Pym 43, 1878). -/
def v2_78 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Gimel, .Lamed, .Ayin, .Dalet, .He],
    [.Yod, .Dalet, .Vav],
    [.Bet, .NunFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Yod, .Ayin, .Shin, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Nun, .Resh]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 43 ∧ verseTotal .Hebrew v2_78 = 1878 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:22 (Pym 29, 2110). -/
def v2_79 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Shin, .Resh, .Yod],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 29 ∧ verseTotal .Hebrew v2_79 = 2110 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:23 (Pym 65, 4374). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Lamed, .Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Lamed, .Mem, .Tet, .He],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Resh, .Bet, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 65 ∧ verseTotal .Hebrew v2_80 = 4374 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:24 (Pym 76, 3769). -/
def v2_81 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.He, .Het, .Lamed],
    [.Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Lamed, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .He],
    [.He, .Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 76 ∧ verseTotal .Hebrew v2_81 = 3769 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:25 (Pym 70, 4549). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Yod, .He, .Vav]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 70 ∧ verseTotal .Hebrew v2_82 = 4549 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:26 (Pym 35, 2249). -/
def v2_83 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Shin, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Zayin, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Kaf, .Lamed, .Vav, .Bet]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 35 ∧ verseTotal .Hebrew v2_83 = 2249 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:27 (Pym 47, 3474). -/
def v2_84 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.He, .Resh, .Mem, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Bet, .Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Yod, .Yod, .NunFinal],
    [.Zayin, .Bet, .Dalet, .Yod],
    [.He, .Shin, .Pe, .Mem, .Yod]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 47 ∧ verseTotal .Hebrew v2_84 = 3474 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:28 (Pym 51, 4013). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Qof, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Pe, .Lamed, .He],
    [.Bet, .Ayin, .Lamed],
    [.Het, .Nun, .NunFinal],
    [.He, .Gimel, .Dalet, .Resh, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Shin, .Mem, .NunFinal],
    [.Yod, .Vav, .Ayin, .Shin]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 51 ∧ verseTotal .Hebrew v2_85 = 4013 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:29 (Pym 49, 3616). -/
def v2_86 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Bet, .Shin, .Resh, .Vav, .NunFinal],
    [.Shin, .Tet, .Resh, .Yod],
    [.He, .Shin, .Resh, .Vav, .Nun, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.Bet, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Shin, .Pe, .Tet],
    [.Bet, .NunFinal],
    [.Ayin, .Dalet, .Lamed, .Yod]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 49 ∧ verseTotal .Hebrew v2_86 = 3616 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:30 (Pym 42, 2464). -/
def v2_87 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Alef, .Vav, .Bet, .Yod, .Lamed],
    [.He, .Yod, .Shin, .Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Yod, .Het, .Dalet, .Yod, .He, .Vav],
    [.He, .Mem, .Resh, .Nun, .Tav, .Yod]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 42 ∧ verseTotal .Hebrew v2_87 = 2464 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:31 (Pym 40, 2281). -/
def v2_88 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Yod, .Zayin, .Yod, .Zayin],
    [.He, .He, .Gimel, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Shin, .Resh, .Yod],
    [.He, .Resh, .Kaf, .Vav, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 40 ∧ verseTotal .Hebrew v2_88 = 2281 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:32 (Pym 56, 2036). -/
def v2_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Dalet, .Vav, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Vav, .Samekh, .Vav, .Pe, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 56 ∧ verseTotal .Hebrew v2_89 = 2036 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:33 (Pym 31, 1762). -/
def v2_90 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Yod, .Vav, .Ayin, .TsadiFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Het, .Vav, .Shin, .Yod],
    [.He, .Alef, .Resh, .Kaf, .Yod],
    [.Resh, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 31 ∧ verseTotal .Hebrew v2_90 = 1762 := ⟨rfl, rfl⟩

/-- 1 Chronicles 27:34 (Pym 44, 2341). -/
def v2_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Alef, .Het, .Yod, .Tav, .Pe, .Lamed],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .NunFinal],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.Vav, .Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 44 ∧ verseTotal .Hebrew v2_91 = 2341 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:1 (Pym 134, 10045). -/
def v2_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Kaf, .Vav, .Shin],
    [.Vav, .Mem, .Qof, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 134 ∧ verseTotal .Hebrew v2_92 = 10045 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:2 (Pym 100, 5076). -/
def v2_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Alef, .Het, .Yod],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Mem, .Nun, .Vav, .Het, .He],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .He, .Dalet, .MemFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 100 ∧ verseTotal .Hebrew v2_93 = 5076 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:3 (Pym 48, 3829). -/
def v2_94 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Dalet, .Mem, .Yod, .MemFinal],
    [.Shin, .Pe, .Kaf, .Tav]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 48 ∧ verseTotal .Hebrew v2_94 = 3829 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:4 (Pym 110, 5214). -/
def v2_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Het, .Resh],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod],
    [.Bet, .Yod],
    [.Resh, .Tsadi, .He],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 110 ∧ verseTotal .Hebrew v2_95 = 5214 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:5 (Pym 64, 3849). -/
def v2_96 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Bet, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 64 ∧ verseTotal .Hebrew v2_96 = 3849 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:6 (Pym 59, 2902). -/
def v2_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav, .Yod],
    [.Vav, .Het, .Tsadi, .Resh, .Vav, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Het, .Resh, .Tav, .Yod],
    [.Bet, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Bet]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 59 ∧ verseTotal .Hebrew v2_97 = 2902 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:7 (Pym 52, 3716). -/
def v2_98 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Het, .Zayin, .Qof],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 52 ∧ verseTotal .Hebrew v2_98 = 3716 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:8 (Pym 105, 6381). -/
def v2_99 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Resh, .Vav],
    [.Vav, .Dalet, .Resh, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .He, .Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 105 ∧ verseTotal .Hebrew v2_99 = 6381 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:9 (Pym 109, 6774). -/
def v2_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Dalet, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .He, .Vav],
    [.Bet, .Lamed, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Nun, .Pe, .Shin],
    [.Het, .Pe, .Tsadi, .He],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Vav, .Tav],
    [.Dalet, .Vav, .Resh, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Tsadi, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Alef, .MemFinal],
    [.Tav, .Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Yod, .Zayin, .Nun, .Yod, .Het, .KafFinal],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 109 ∧ verseTotal .Hebrew v2_100 = 6774 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:10 (Pym 37, 2839). -/
def v2_101 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Resh],
    [.Bet, .KafFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Mem, .Qof, .Dalet, .Shin],
    [.Het, .Zayin, .Qof],
    [.Vav, .Ayin, .Shin, .He]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 37 ∧ verseTotal .Hebrew v2_101 = 2839 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:11 (Pym 71, 5349). -/
def v2_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod, .Vav],
    [.Vav, .Gimel, .Nun, .Zayin, .Kaf, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Dalet, .Resh, .Yod, .Vav],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 71 ∧ verseTotal .Hebrew v2_102 = 5349 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:12 (Pym 76, 6286). -/
def v2_103 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Resh, .Vav, .Het],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 76 ∧ verseTotal .Hebrew v2_103 = 6286 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:13 (Pym 60, 3410). -/
def v2_104 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 60 ∧ verseTotal .Hebrew v2_104 = 3410 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:14 (Pym 62, 1977). -/
def v2_105 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .He, .Bet],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Zayin, .He, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Bet, .Vav, .Dalet, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Bet, .Vav, .Dalet, .He]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 62 ∧ verseTotal .Hebrew v2_105 = 1977 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:15 (Pym 92, 7178). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Mem, .Nun, .Resh, .Vav, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Nun, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .Nun, .Resh, .Tav, .Yod, .He],
    [.Vav, .Lamed, .Mem, .Nun, .Resh, .Vav, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .Nun, .Resh, .Tav, .Yod, .He],
    [.Kaf, .Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Mem, .Nun, .Vav, .Resh, .He],
    [.Vav, .Mem, .Nun, .Vav, .Resh, .He]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 92 ∧ verseTotal .Hebrew v2_106 = 7178 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:16 (Pym 49, 4422). -/
def v2_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Lamed, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Shin, .Lamed, .Het, .NunFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Lamed, .Het, .Nun, .Vav, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 49 ∧ verseTotal .Hebrew v2_107 = 4422 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:17 (Pym 81, 5440). -/
def v2_108 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Zayin, .Lamed, .Gimel, .Vav, .Tav],
    [.Vav, .He, .Mem, .Zayin, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .He, .Qof, .Shin, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Lamed, .Kaf, .Pe, .Vav, .Resh, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Kaf, .Pe, .Vav, .Resh],
    [.Vav, .Kaf, .Pe, .Vav, .Resh],
    [.Vav, .Lamed, .Kaf, .Pe, .Vav, .Resh, .Yod],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Lamed, .Kaf, .Pe, .Vav, .Resh],
    [.Vav, .Kaf, .Pe, .Vav, .Resh]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 81 ∧ verseTotal .Hebrew v2_108 = 5440 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:18 (Pym 71, 4812). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Zayin, .Bet, .Het],
    [.He, .Qof, .Tet, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Mem, .Zayin, .Qof, .Qof],
    [.Bet, .Mem, .Shin, .Qof, .Lamed],
    [.Vav, .Lamed, .Tav, .Bet, .Nun, .Yod, .Tav],
    [.He, .Mem, .Resh, .Kaf, .Bet, .He],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Lamed, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Samekh, .Kaf, .Kaf, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 71 ∧ verseTotal .Hebrew v2_109 = 4812 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:19 (Pym 36, 2448). -/
def v2_110 : VerseOf .Hebrew := [
    [.He, .Kaf, .Lamed],
    [.Bet, .Kaf, .Tav, .Bet],
    [.Mem, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod],
    [.He, .Shin, .Kaf, .Yod, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Vav, .Tav],
    [.He, .Tav, .Bet, .Nun, .Yod, .Tav]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 36 ∧ verseTotal .Hebrew v2_110 = 2448 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:20 (Pym 98, 5690). -/
def v2_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Kaf, .Lamed, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 98 ∧ verseTotal .Hebrew v2_111 = 5690 := ⟨rfl, rfl⟩

/-- 1 Chronicles 28:21 (Pym 91, 3662). -/
def v2_112 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet],
    [.Bet, .Het, .Kaf, .Mem, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Vav, .Dalet, .He],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 91 ∧ verseTotal .Hebrew v2_112 = 3662 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:1 (Pym 83, 2581). -/
def v2_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Het, .Dalet],
    [.Bet, .Het, .Resh],
    [.Bet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Resh, .KafFinal],
    [.Vav, .He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 83 ∧ verseTotal .Hebrew v2_113 = 2581 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:2 (Pym 118, 6454). -/
def v2_114 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .Lamed],
    [.Kaf, .Het, .Yod],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Nun, .Het, .Shin, .Tav],
    [.Lamed, .Nun, .Het, .Shin, .Tav],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Bet, .Nun, .Yod],
    [.Shin, .He, .MemFinal],
    [.Vav, .Mem, .Lamed, .Vav, .Alef, .Yod, .MemFinal],
    [.Alef, .Bet, .Nun, .Yod],
    [.Pe, .Vav, .KafFinal],
    [.Vav, .Resh, .Qof, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Shin, .Yod, .Shin],
    [.Lamed, .Resh, .Bet]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 118 ∧ verseTotal .Hebrew v2_114 = 6454 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:3 (Pym 68, 4847). -/
def v2_115 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Bet, .Resh, .Tsadi, .Vav, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Yod],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Qof, .Dalet, .Shin]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 68 ∧ verseTotal .Hebrew v2_115 = 4847 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:4 (Pym 59, 4618). -/
def v2_116 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh, .Yod],
    [.Zayin, .He, .Bet],
    [.Mem, .Zayin, .He, .Bet],
    [.Alef, .Vav, .Pe, .Yod, .Resh],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Zayin, .Qof, .Qof],
    [.Lamed, .Tet, .Vav, .Het],
    [.Qof, .Yod, .Resh, .Vav, .Tav],
    [.He, .Bet, .Tav, .Yod, .MemFinal]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 59 ∧ verseTotal .Hebrew v2_116 = 4618 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:5 (Pym 60, 2426). -/
def v2_117 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .He, .Bet],
    [.Lamed, .Zayin, .He, .Bet],
    [.Vav, .Lamed, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Bet, .Yod, .Dalet],
    [.Het, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Mem, .Tav, .Nun, .Dalet, .Bet],
    [.Lamed, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Yod, .Dalet, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 60 ∧ verseTotal .Hebrew v2_117 = 2426 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:6 (Pym 58, 5052). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Dalet, .Bet, .Vav],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Shin, .Resh, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 58 ∧ verseTotal .Hebrew v2_118 = 5052 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:7 (Pym 106, 7743). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Vav, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Resh, .Kaf, .Nun, .Yod, .MemFinal],
    [.Resh, .Bet, .Vav],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.Resh, .Bet, .Vav],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 106 ∧ verseTotal .Hebrew v2_119 = 7743 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:8 (Pym 45, 2714). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Vav, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Yod, .Het, .Yod, .Alef, .Lamed],
    [.He, .Gimel, .Resh, .Shin, .Nun, .Yod]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 45 ∧ verseTotal .Hebrew v2_120 = 2714 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:9 (Pym 59, 2960). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Tav, .Nun, .Dalet, .Bet, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Lamed, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.He, .Tav, .Nun, .Dalet, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Het],
    [.Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 59 ∧ verseTotal .Hebrew v2_121 = 2960 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:10 (Pym 72, 3058). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Mem, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 72 ∧ verseTotal .Hebrew v2_122 = 3058 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:11 (Pym 75, 4027). -/
def v2_123 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.Vav, .He, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .He, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Vav, .He, .Nun, .Tsadi, .Het],
    [.Vav, .He, .He, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .He, .Mem, .Tav, .Nun, .Shin, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Shin]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 75 ∧ verseTotal .Hebrew v2_123 = 4027 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:12 (Pym 58, 2326). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Shin, .Resh],
    [.Vav, .He, .Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Vav, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Het],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Vav, .Bet, .Yod, .Dalet, .KafFinal],
    [.Lamed, .Gimel, .Dalet, .Lamed],
    [.Vav, .Lamed, .Het, .Zayin, .Qof],
    [.Lamed, .Kaf, .Lamed]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 58 ∧ verseTotal .Hebrew v2_124 = 2326 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:13 (Pym 38, 2480). -/
def v2_125 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Tav, .Pe, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 38 ∧ verseTotal .Hebrew v2_125 = 2480 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:14 (Pym 51, 2531). -/
def v2_126 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Vav, .Mem, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Tsadi, .Resh],
    [.Kaf, .Het],
    [.Lamed, .He, .Tav, .Nun, .Dalet, .Bet],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Mem, .KafFinal],
    [.He, .Kaf, .Lamed],
    [.Vav, .Mem, .Yod, .Dalet, .KafFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 51 ∧ verseTotal .Hebrew v2_126 = 2531 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:15 (Pym 54, 2761). -/
def v2_127 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Kaf, .Tsadi, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Vav, .He]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 54 ∧ verseTotal .Hebrew v2_127 = 2761 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:16 (Pym 59, 2888). -/
def v2_128 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .He, .Mem, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Nun, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Lamed, .KafFinal],
    [.He, .Kaf, .Lamed]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 59 ∧ verseTotal .Hebrew v2_128 = 2888 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:17 (Pym 88, 6356). -/
def v2_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Het, .NunFinal],
    [.Lamed, .Bet, .Bet],
    [.Vav, .Mem, .Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Tav, .Resh, .Tsadi, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Yod, .Shin, .Resh],
    [.Lamed, .Bet, .Bet, .Yod],
    [.He, .Tav, .Nun, .Dalet, .Bet, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Pe, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Lamed, .He, .Tav, .Nun, .Dalet, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 88 ∧ verseTotal .Hebrew v2_129 = 6356 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:18 (Pym 69, 4139). -/
def v2_130 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Resh, .He],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 69 ∧ verseTotal .Hebrew v2_130 = 4139 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:19 (Pym 69, 5708). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Tav, .NunFinal],
    [.Lamed, .Bet, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Ayin, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Het, .Qof, .Yod, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Kaf, .Lamed],
    [.Vav, .Lamed, .Bet, .Nun, .Vav, .Tav],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 69 ∧ verseTotal .Hebrew v2_131 = 5708 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:20 (Pym 83, 3351). -/
def v2_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 83 ∧ verseTotal .Hebrew v2_132 = 3351 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:21 (Pym 90, 3845). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Het, .Resh, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Nun, .Samekh, .Kaf, .Yod, .He, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 90 ∧ verseTotal .Hebrew v2_133 = 3845 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:22 (Pym 85, 3696). -/
def v2_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Gimel, .Yod, .Dalet],
    [.Vav, .Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.Lamed, .Kaf, .He, .NunFinal]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 85 ∧ verseTotal .Hebrew v2_134 = 3696 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:23 (Pym 54, 3085). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Lamed, .Het],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 54 ∧ verseTotal .Hebrew v2_135 = 3085 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:24 (Pym 48, 2955). -/
def v2_136 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Nun, .Tav, .Nun, .Vav],
    [.Yod, .Dalet],
    [.Tav, .Het, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 48 ∧ verseTotal .Hebrew v2_136 = 2955 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:25 (Pym 75, 4493). -/
def v2_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 75 ∧ verseTotal .Hebrew v2_137 = 4493 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:26 (Pym 22, 1183). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 22 ∧ verseTotal .Hebrew v2_138 = 1183 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:27 (Pym 65, 5157). -/
def v2_139 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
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
    [.Vav, .Shin, .Lamed, .Vav, .Shin]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 65 ∧ verseTotal .Hebrew v2_139 = 5157 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:28 (Pym 45, 3240). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Bet, .Shin, .Yod, .Bet, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Shin, .Bet, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 45 ∧ verseTotal .Hebrew v2_140 = 3240 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:29 (Pym 80, 3988). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Mem, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Alef, .He],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Gimel, .Dalet],
    [.He, .Het, .Zayin, .He]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 80 ∧ verseTotal .Hebrew v2_141 = 3988 := ⟨rfl, rfl⟩

/-- 1 Chronicles 29:30 (Pym 59, 4752). -/
def v2_142 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .He, .Ayin, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 59 ∧ verseTotal .Hebrew v2_142 = 4752 := ⟨rfl, rfl⟩
