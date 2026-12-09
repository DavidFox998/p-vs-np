/-!
# The Tapestry — Tanakh 38-1Chr, part 2 of 3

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


/-- 1 Chronicles 9:38 (Pym 48, 2752). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Lamed, .Vav, .Tav],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Mem, .Alef, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.He, .MemFinal],
    [.Nun, .Gimel, .Dalet],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 48 ∧ verseTotal .Hebrew v1_0 = 2752 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:39 (Pym 73, 5820). -/
def v1_1 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Resh],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Qof, .Yod, .Shin],
    [.Vav, .Qof, .Yod, .Shin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Vav, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Bet, .Ayin, .Lamed]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 73 ∧ verseTotal .Hebrew v1_1 = 5820 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:40 (Pym 34, 1822). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Mem, .Resh, .Yod, .Bet],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .Mem, .Resh, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Yod, .Kaf, .He]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 34 ∧ verseTotal .Hebrew v1_2 = 1822 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:41 (Pym 22, 1469). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Yod, .Kaf, .He],
    [.Pe, .Yod, .Tav, .Vav, .NunFinal],
    [.Vav, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Het, .Resh, .Ayin]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 22 ∧ verseTotal .Hebrew v1_3 = 1469 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:42 (Pym 62, 4500). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Zayin],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Resh, .He],
    [.Vav, .Yod, .Ayin, .Resh, .He],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Mem, .Tav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Mem, .Resh, .Yod],
    [.Vav, .Zayin, .Mem, .Resh, .Yod],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Vav, .Tsadi, .Alef]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 62 ∧ verseTotal .Hebrew v1_4 = 4500 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:43 (Pym 38, 1724). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Tsadi, .Alef],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Ayin, .Alef],
    [.Vav, .Resh, .Pe, .Yod, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Ayin, .Shin, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Tsadi, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 38 ∧ verseTotal .Hebrew v1_5 = 1724 := ⟨rfl, rfl⟩

/-- 1 Chronicles 9:44 (Pym 63, 3825). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Tsadi, .Lamed],
    [.Shin, .Shin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Qof, .MemFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .He],
    [.Vav, .Het, .Nun, .NunFinal],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tsadi, .Lamed]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 63 ∧ verseTotal .Hebrew v1_6 = 3825 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:1 (Pym 57, 4123). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 57 ∧ verseTotal .Hebrew v1_7 = 4123 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:2 (Pym 72, 5414). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Qof, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Shin, .Vav, .Ayin],
    [.Bet, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 72 ∧ verseTotal .Hebrew v1_8 = 5414 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:3 (Pym 46, 2673). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Bet, .Dalet],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.He, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Vav, .Yod, .Het, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 46 ∧ verseTotal .Hebrew v1_9 = 2673 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:4 (Pym 101, 5229). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Vav, .Dalet, .Qof, .Resh, .Nun, .Yod],
    [.Bet, .He],
    [.Pe, .NunFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.He, .Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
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
theorem v1_10_pair : verseCount .Hebrew v1_10 = 101 ∧ verseTotal .Hebrew v1_10 = 5229 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:5 (Pym 38, 2393). -/
def v1_11 : VerseOf .Hebrew := [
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
    [.He, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Mem, .Tav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 38 ∧ verseTotal .Hebrew v1_11 = 2393 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:6 (Pym 31, 2845). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Mem, .Tav, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 31 ∧ verseTotal .Hebrew v1_12 = 2845 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:7 (Pym 77, 4691). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Mem, .Tav, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 77 ∧ verseTotal .Hebrew v1_13 = 4691 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:8 (Pym 63, 4435). -/
def v1_14 : VerseOf .Hebrew := [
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
    [.Bet, .Nun, .Yod, .Vav],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .He, .Resh],
    [.Gimel, .Lamed, .Bet, .Ayin]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 63 ∧ verseTotal .Hebrew v1_14 = 4435 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:9 (Pym 64, 5389). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Shin, .Yod, .Tet, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Bet, .Shin, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 64 ∧ verseTotal .Hebrew v1_15 = 5389 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:10 (Pym 41, 3272). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Gimel, .Lamed, .Tav, .Vav],
    [.Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Gimel, .Vav, .NunFinal]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 41 ∧ verseTotal .Hebrew v1_16 = 3272 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:11 (Pym 37, 3466). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Bet, .Yod, .Shin],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 37 ∧ verseTotal .Hebrew v1_17 = 3466 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:12 (Pym 93, 7072). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Vav, .Pe, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Vav, .Pe, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Yod, .Bet, .Yod, .Shin, .He],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod, .Bet, .Shin],
    [.Vav, .Yod, .Tsadi, .Vav, .Mem, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 93 ∧ verseTotal .Hebrew v1_18 = 7072 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:13 (Pym 58, 3981). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Mem, .Ayin, .Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Resh],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .Alef, .Vav, .Bet],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 58 ∧ verseTotal .Hebrew v1_19 = 3981 := ⟨rfl, rfl⟩

/-- 1 Chronicles 10:14 (Pym 40, 2057). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Dalet, .Resh, .Shin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .He, .Vav],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 40 ∧ verseTotal .Hebrew v1_20 = 2057 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:1 (Pym 46, 2325). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Ayin, .Tsadi, .Mem, .KafFinal],
    [.Vav, .Bet, .Shin, .Resh, .KafFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 46 ∧ verseTotal .Hebrew v1_21 = 2325 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:2 (Pym 106, 8298). -/
def v1_22 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Vav, .He, .Mem, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 106 ∧ verseTotal .Hebrew v1_22 = 8298 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:3 (Pym 97, 5192). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Mem, .Shin, .Het, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Shin, .Mem, .Vav, .Alef, .Lamed]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 97 ∧ verseTotal .Hebrew v1_23 = 5192 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:4 (Pym 46, 2424). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Yod, .Alef],
    [.Yod, .Bet, .Vav, .Samekh],
    [.Vav, .Shin, .MemFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 46 ∧ verseTotal .Hebrew v1_24 = 2424 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:5 (Pym 57, 2722). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Bet, .Vav, .Samekh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.He, .Nun, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Dalet, .Tav],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 57 ∧ verseTotal .Hebrew v1_25 = 2722 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:6 (Pym 68, 3769). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Shin, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Resh, .Alef, .Shin]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 68 ∧ verseTotal .Hebrew v1_26 = 3769 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:7 (Pym 29, 1295). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Mem, .Tsadi, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 29 ∧ verseTotal .Hebrew v1_27 = 1295 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:8 (Pym 46, 2043). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Mem, .NunFinal],
    [.He, .Mem, .Lamed, .Vav, .Alef],
    [.Vav, .Ayin, .Dalet],
    [.He, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Yod, .Vav, .Alef, .Bet],
    [.Yod, .Het, .Yod, .He],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 46 ∧ verseTotal .Hebrew v1_28 = 2043 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:9 (Pym 30, 847). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 30 ∧ verseTotal .Hebrew v1_29 = 847 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:10 (Pym 72, 4339). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Tav, .Het, .Zayin, .Qof, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .Kaf, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 72 ∧ verseTotal .Hebrew v1_30 = 4339 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:11 (Pym 78, 6246). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Yod, .Shin, .Bet, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Vav, .Resh, .Resh],
    [.Alef, .Tav],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 78 ∧ verseTotal .Hebrew v1_31 = 6246 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:12 (Pym 38, 1564). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet, .Vav],
    [.He, .Alef, .Het, .Vav, .Het, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 38 ∧ verseTotal .Hebrew v1_32 = 1564 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:13 (Pym 79, 5215). -/
def v1_33 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Pe, .Samekh],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Het, .Lamed, .Qof, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Lamed, .Alef, .He],
    [.Shin, .Ayin, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Nun, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 79 ∧ verseTotal .Hebrew v1_33 = 5215 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:14 (Pym 54, 3807). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Het, .Lamed, .Qof, .He],
    [.Vav, .Yod, .Tsadi, .Yod, .Lamed, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Shin, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 54 ∧ verseTotal .Hebrew v1_34 = 3807 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:15 (Pym 66, 5059). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Resh],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Tav],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Vav, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Het, .Nun, .He],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 66 ∧ verseTotal .Hebrew v1_35 = 5059 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:16 (Pym 33, 1703). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Zayin],
    [.Bet, .Mem, .Tsadi, .Vav, .Dalet, .He],
    [.Vav, .Nun, .Tsadi, .Yod, .Bet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.Bet, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 33 ∧ verseTotal .Hebrew v1_36 = 1703 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:17 (Pym 41, 3125). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Vav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Shin, .Qof, .Nun, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Bet, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 41 ∧ verseTotal .Hebrew v1_37 = 3125 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:18 (Pym 93, 6316). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Ayin, .Vav],
    [.He, .Shin, .Lamed, .Shin, .He],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Bet, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .KafFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 93 ∧ verseTotal .Hebrew v1_38 = 6316 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:19 (Pym 93, 7671). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Lamed, .He, .Yod],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Zayin, .Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Tav, .He],
    [.Bet, .Nun, .Pe, .Shin, .Vav, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .Vav, .Tav, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Tav, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 93 ∧ verseTotal .Hebrew v1_39 = 7671 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:20 (Pym 65, 5170). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Yod],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.He, .Vav, .Alef],
    [.He, .Yod, .He],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Resh, .Resh],
    [.Alef, .Tav],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Lamed, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 65 ∧ verseTotal .Hebrew v1_40 = 5170 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:21 (Pym 40, 2610). -/
def v1_41 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.He, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 40 ∧ verseTotal .Hebrew v1_41 = 2610 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:22 (Pym 87, 4396). -/
def v1_42 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Bet, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Het, .Yod, .Lamed],
    [.Resh, .Bet],
    [.Pe, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.Qof, .Bet, .Tsadi, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Vav, .He, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Vav, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Gimel]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 87 ∧ verseTotal .Hebrew v1_42 = 4396 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:23 (Pym 99, 5891). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .He],
    [.Het, .Mem, .Shin],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Bet, .Yod, .Dalet],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Het, .Nun, .Yod, .Tav],
    [.Kaf, .Mem, .Nun, .Vav, .Resh],
    [.Alef, .Resh, .Gimel, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Vav, .Yod, .Gimel, .Zayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Het, .Nun, .Yod, .Tav],
    [.Mem, .Yod, .Dalet],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Yod, .He, .Resh, .Gimel, .He, .Vav],
    [.Bet, .Het, .Nun, .Yod, .Tav, .Vav]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 99 ∧ verseTotal .Hebrew v1_43 = 5891 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:24 (Pym 36, 1926). -/
def v1_44 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Vav, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 36 ∧ verseTotal .Hebrew v1_44 = 1926 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:25 (Pym 51, 3004). -/
def v1_45 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.He, .Nun, .Vav],
    [.Nun, .Kaf, .Bet, .Dalet],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Lamed],
    [.He, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Lamed, .Alef],
    [.Bet, .Alef],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .He, .Vav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Mem, .Ayin, .Tav, .Vav]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 51 ∧ verseTotal .Hebrew v1_45 = 3004 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:26 (Pym 42, 1515). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Lamed, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Dalet, .Vav, .Dalet, .Vav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 42 ∧ verseTotal .Hebrew v1_46 = 1515 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:27 (Pym 19, 1481). -/
def v1_47 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .He, .Resh, .Vav, .Resh, .Yod],
    [.Het, .Lamed, .TsadiFinal],
    [.He, .Pe, .Lamed, .Vav, .Nun, .Yod]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 19 ∧ verseTotal .Hebrew v1_47 = 1481 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:28 (Pym 28, 2625). -/
def v1_48 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh, .Alef],
    [.Bet, .NunFinal],
    [.Ayin, .Qof, .Shin],
    [.He, .Tav, .Qof, .Vav, .Ayin, .Yod],
    [.Alef, .Bet, .Yod, .Ayin, .Zayin, .Resh],
    [.He, .Ayin, .Nun, .Tav, .Vav, .Tav, .Yod]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 28 ∧ verseTotal .Hebrew v1_48 = 2625 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:29 (Pym 19, 973). -/
def v1_49 : VerseOf .Hebrew := [
    [.Samekh, .Bet, .Kaf, .Yod],
    [.He, .Het, .Shin, .Tav, .Yod],
    [.Ayin, .Yod, .Lamed, .Yod],
    [.He, .Alef, .Het, .Vav, .Het, .Yod]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 19 ∧ verseTotal .Hebrew v1_49 = 973 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:30 (Pym 26, 1590). -/
def v1_50 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh, .Yod],
    [.He, .Nun, .Tet, .Pe, .Tav, .Yod],
    [.Het, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Nun, .He],
    [.He, .Nun, .Tet, .Vav, .Pe, .Tav, .Yod]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 26 ∧ verseTotal .Hebrew v1_50 = 1590 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:31 (Pym 34, 2306). -/
def v1_51 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Resh, .Yod, .Bet, .Yod],
    [.Mem, .Gimel, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod, .He],
    [.He, .Pe, .Resh, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 34 ∧ verseTotal .Hebrew v1_51 = 2306 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:32 (Pym 23, 1466). -/
def v1_52 : VerseOf .Hebrew := [
    [.Het, .Vav, .Resh, .Yod],
    [.Mem, .Nun, .Het, .Lamed, .Yod],
    [.Gimel, .Ayin, .Shin],
    [.Alef, .Bet, .Yod, .Alef, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .Tav, .Yod]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 23 ∧ verseTotal .Hebrew v1_52 = 1466 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:33 (Pym 25, 1313). -/
def v1_53 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.He, .Bet, .Het, .Resh, .Vav, .Mem, .Yod],
    [.Alef, .Lamed, .Yod, .Het, .Bet, .Alef],
    [.He, .Shin, .Ayin, .Lamed, .Bet, .Nun, .Yod]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 25 ∧ verseTotal .Hebrew v1_53 = 1313 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:34 (Pym 27, 1784). -/
def v1_54 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.He, .Shin, .MemFinal],
    [.He, .Gimel, .Zayin, .Vav, .Nun, .Yod],
    [.Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Gimel, .He],
    [.He, .He, .Resh, .Resh, .Yod]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 27 ∧ verseTotal .Hebrew v1_54 = 1784 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:35 (Pym 25, 1462). -/
def v1_55 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod, .Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Kaf, .Resh],
    [.He, .He, .Resh, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .Pe, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Vav, .Resh]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 25 ∧ verseTotal .Hebrew v1_55 = 1462 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:36 (Pym 18, 1162). -/
def v1_56 : VerseOf .Hebrew := [
    [.Het, .Pe, .Resh],
    [.He, .Mem, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Het, .Yod, .He],
    [.He, .Pe, .Lamed, .Nun, .Yod]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 18 ∧ verseTotal .Hebrew v1_56 = 1162 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:37 (Pym 20, 1011). -/
def v1_57 : VerseOf .Hebrew := [
    [.Het, .Tsadi, .Resh, .Vav],
    [.He, .Kaf, .Resh, .Mem, .Lamed, .Yod],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Bet, .NunFinal],
    [.Alef, .Zayin, .Bet, .Yod]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 20 ∧ verseTotal .Hebrew v1_57 = 1011 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:38 (Pym 20, 1086). -/
def v1_58 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Bet, .Het, .Resh],
    [.Bet, .NunFinal],
    [.He, .Gimel, .Resh, .Yod]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 20 ∧ verseTotal .Hebrew v1_58 = 1086 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:39 (Pym 35, 2079). -/
def v1_59 : VerseOf .Hebrew := [
    [.Tsadi, .Lamed, .Qof],
    [.He, .Ayin, .Mem, .Vav, .Nun, .Yod],
    [.Nun, .Het, .Resh, .Yod],
    [.He, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Shin, .Alef],
    [.Kaf, .Lamed, .Yod],
    [.Yod, .Vav, .Alef, .Bet],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 35 ∧ verseTotal .Hebrew v1_59 = 2079 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:40 (Pym 17, 1736). -/
def v1_60 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .Resh, .Alef],
    [.He, .Yod, .Tav, .Resh, .Yod],
    [.Gimel, .Resh, .Bet],
    [.He, .Yod, .Tav, .Resh, .Yod]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 17 ∧ verseTotal .Hebrew v1_60 = 1736 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:41 (Pym 18, 759). -/
def v1_61 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Resh, .Yod, .He],
    [.He, .Het, .Tav, .Yod],
    [.Zayin, .Bet, .Dalet],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Lamed, .Yod]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 18 ∧ verseTotal .Hebrew v1_61 = 759 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:42 (Pym 39, 2387). -/
def v1_62 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .Yod, .Nun, .Alef],
    [.Bet, .NunFinal],
    [.Shin, .Yod, .Zayin, .Alef],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Shin],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 39 ∧ verseTotal .Hebrew v1_62 = 2387 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:43 (Pym 20, 1211). -/
def v1_63 : VerseOf .Hebrew := [
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Yod, .Vav, .Shin, .Pe, .Tet],
    [.He, .Mem, .Tav, .Nun, .Yod]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 20 ∧ verseTotal .Hebrew v1_63 = 1211 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:44 (Pym 33, 3077). -/
def v1_64 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Yod, .Alef],
    [.He, .Ayin, .Shin, .Tav, .Resh, .Tav, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Ayin, .Vav, .Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Vav, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Ayin, .Resh, .Yod]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 33 ∧ verseTotal .Hebrew v1_64 = 3077 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:45 (Pym 25, 1292). -/
def v1_65 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Resh, .Yod],
    [.Vav, .Yod, .Het, .Alef],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Tav, .Yod, .Tsadi, .Yod]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 25 ∧ verseTotal .Hebrew v1_65 = 1292 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:46 (Pym 43, 1540). -/
def v1_66 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.He, .Mem, .Het, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Yod, .Bet, .Yod],
    [.Vav, .Yod, .Vav, .Shin, .Vav, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Nun, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .Mem, .He],
    [.He, .Mem, .Vav, .Alef, .Bet, .Yod]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 43 ∧ verseTotal .Hebrew v1_66 = 1540 := ⟨rfl, rfl⟩

/-- 1 Chronicles 11:47 (Pym 23, 739). -/
def v1_67 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Vav, .Bet, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin, .Yod, .Alef, .Lamed],
    [.He, .Mem, .Tsadi, .Bet, .Yod, .He]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 23 ∧ verseTotal .Hebrew v1_67 = 739 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:1 (Pym 62, 2577). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Tsadi, .Yod, .Qof, .Lamed, .Gimel],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Yod, .Shin],
    [.Vav, .He, .Mem, .He],
    [.Bet, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Zayin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 62 ∧ verseTotal .Hebrew v1_68 = 2577 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:2 (Pym 52, 3578). -/
def v1_69 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Qof, .Yod],
    [.Qof, .Shin, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Qof, .Shin, .Tav],
    [.Mem, .Alef, .Het, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 52 ∧ verseTotal .Hebrew v1_69 = 3578 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:3 (Pym 63, 4063). -/
def v1_70 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Het, .Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Vav, .Alef, .Shin],
    [.Bet, .Nun, .Yod],
    [.He, .Shin, .Mem, .Ayin, .He],
    [.He, .Gimel, .Bet, .Ayin, .Tav, .Yod],
    [.Vav, .Yod, .Zayin, .Vav, .Alef, .Lamed],
    [.Vav, .Pe, .Lamed, .Tet],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Mem, .Vav, .Tav],
    [.Vav, .Bet, .Resh, .Kaf, .He],
    [.Vav, .Yod, .He, .Vav, .Alef],
    [.He, .Ayin, .Nun, .Tav, .Tav, .Yod]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 63 ∧ verseTotal .Hebrew v1_70 = 4063 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:4 (Pym 33, 2271). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Gimel, .Bet, .Ayin, .Vav, .Nun, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 33 ∧ verseTotal .Hebrew v1_71 = 2271 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:5 (Pym 31, 1130). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.He, .Gimel, .Dalet, .Resh, .Tav, .Yod]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 31 ∧ verseTotal .Hebrew v1_72 = 1130 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:6 (Pym 39, 2215). -/
def v1_73 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Ayin, .Vav, .Zayin, .Yod],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Vav, .Bet, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Shin, .Mem, .Resh, .Yod, .He, .Vav],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .He, .Vav],
    [.He, .Het, .Resh, .Yod, .Pe, .Yod]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 39 ∧ verseTotal .Hebrew v1_73 = 2215 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:7 (Pym 35, 1927). -/
def v1_74 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Qof, .Nun, .He],
    [.Vav, .Yod, .Shin, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Zayin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .MemFinal],
    [.He, .Qof, .Resh, .Het, .Yod, .MemFinal]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 35 ∧ verseTotal .Hebrew v1_74 = 1927 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:8 (Pym 27, 790). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .Alef, .Lamed, .He],
    [.Vav, .Zayin, .Bet, .Dalet, .Yod, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Resh, .Het, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Dalet, .Vav, .Resh]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 27 ∧ verseTotal .Hebrew v1_75 = 790 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:9 (Pym 90, 3605). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Gimel, .Dalet, .Yod],
    [.Nun, .Bet, .Dalet, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Mem, .Tsadi, .Dalet],
    [.Mem, .Dalet, .Bet, .Resh, .He],
    [.Gimel, .Bet, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Resh, .Kaf, .Yod],
    [.Tsadi, .Nun, .He],
    [.Vav, .Resh, .Mem, .Het],
    [.Vav, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Tsadi, .Bet, .Alef, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .He, .Resh]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 90 ∧ verseTotal .Hebrew v1_76 = 3605 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:10 (Pym 26, 1928). -/
def v1_77 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Resh],
    [.He, .Resh, .Alef, .Shin],
    [.Ayin, .Bet, .Dalet, .Yod, .He],
    [.He, .Shin, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.He, .Shin, .Lamed, .Shin, .Yod]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 26 ∧ verseTotal .Hebrew v1_77 = 1928 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:11 (Pym 21, 1360). -/
def v1_78 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Mem, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He],
    [.He, .Het, .Mem, .Shin, .Yod]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 21 ∧ verseTotal .Hebrew v1_78 = 1360 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:12 (Pym 17, 1554). -/
def v1_79 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .Yod],
    [.He, .Shin, .Shin, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Bet, .Ayin, .Yod]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 17 ∧ verseTotal .Hebrew v1_79 = 1554 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:13 (Pym 22, 1378). -/
def v1_80 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Alef, .Lamed, .Zayin, .Bet, .Dalet],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 22 ∧ verseTotal .Hebrew v1_80 = 1378 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:14 (Pym 24, 2338). -/
def v1_81 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Mem, .Kaf, .Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 24 ∧ verseTotal .Hebrew v1_81 = 2338 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:15 (Pym 38, 1202). -/
def v1_82 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Mem, .Alef, .He],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Alef, .Lamed, .PeFinal]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 38 ∧ verseTotal .Hebrew v1_82 = 1202 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:16 (Pym 75, 4709). -/
def v1_83 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Mem, .Mem, .Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Dalet, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Lamed, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .Lamed, .Mem, .Ayin, .Resh, .Bet]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 75 ∧ verseTotal .Hebrew v1_83 = 4709 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:17 (Pym 32, 657). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Tsadi, .Dalet],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 32 ∧ verseTotal .Hebrew v1_84 = 657 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:18 (Pym 107, 4586). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Ayin, .Zayin, .Resh, .Nun, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Lamed, .Yod, .Het, .Dalet],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Resh, .Mem, .Vav, .Tav, .Nun, .Yod],
    [.Lamed, .Tsadi, .Resh, .Yod],
    [.Bet, .Lamed, .Alef],
    [.Het, .Mem, .Samekh],
    [.Bet, .Kaf, .Pe, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Vav, .Kaf, .Het]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 107 ∧ verseTotal .Hebrew v1_85 = 4586 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:19 (Pym 95, 6309). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Lamed, .Bet, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Shin, .Yod],
    [.Resh, .Alef, .Shin],
    [.He, .Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Bet, .NunFinal],
    [.Yod, .Shin, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Zayin, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Yod, .Qof, .Bet, .Lamed, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Dalet]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 95 ∧ verseTotal .Hebrew v1_86 = 6309 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:20 (Pym 94, 5787). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Nun, .Shin, .He],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Bet, .Alef, .Vav],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Zayin, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Tsadi, .He],
    [.Shin, .Lamed, .Het, .He, .Vav],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Yod, .Nun, .Vav],
    [.Yod, .Pe, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 94 ∧ verseTotal .Hebrew v1_87 = 5787 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:21 (Pym 84, 4077). -/
def v1_88 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tsadi, .Yod, .Qof, .Lamed, .Gimel],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Shin, .He],
    [.Ayin, .Dalet, .Nun, .Het],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Yod, .Dalet, .Yod, .Ayin, .Alef, .Lamed],
    [.Vav, .Mem, .Yod, .Kaf, .Alef, .Lamed],
    [.Vav, .Yod, .Vav, .Zayin, .Bet, .Dalet],
    [.Vav, .Alef, .Lamed, .Yod, .He, .Vav, .Alef],
    [.Vav, .Tsadi, .Lamed, .Tav, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Nun, .Shin, .He]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 84 ∧ verseTotal .Hebrew v1_88 = 4077 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:22 (Pym 47, 1666). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Ayin, .Zayin, .Resh, .Vav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Dalet],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tsadi, .Bet, .Alef]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 47 ∧ verseTotal .Hebrew v1_89 = 1666 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:23 (Pym 48, 1559). -/
def v1_90 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Ayin, .Zayin, .Resh, .Vav],
    [.Ayin, .Dalet],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Kaf, .Mem, .Het, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 48 ∧ verseTotal .Hebrew v1_90 = 1559 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:24 (Pym 61, 2722). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Samekh, .Pe, .Resh, .Yod],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Lamed, .He, .Samekh, .Bet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 61 ∧ verseTotal .Hebrew v1_91 = 2722 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:25 (Pym 45, 3104). -/
def v1_92 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Nun, .Shin, .Alef, .Yod],
    [.Tsadi, .Nun, .He],
    [.Vav, .Resh, .Mem, .Het],
    [.Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod],
    [.Tsadi, .Bet, .Alef]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 45 ∧ verseTotal .Hebrew v1_92 = 3104 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:26 (Pym 35, 1995). -/
def v1_93 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Tsadi, .Bet, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 35 ∧ verseTotal .Hebrew v1_93 = 1995 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:27 (Pym 26, 2090). -/
def v1_94 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Yod],
    [.Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 26 ∧ verseTotal .Hebrew v1_94 = 2090 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:28 (Pym 38, 2607). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.He, .Nun, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 38 ∧ verseTotal .Hebrew v1_95 = 2607 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:29 (Pym 37, 2798). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Nun, .Ayin, .Resh],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Het, .Yod, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 37 ∧ verseTotal .Hebrew v1_96 = 2798 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:30 (Pym 56, 5008). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Mem, .Resh, .Bet, .Yod, .Tav, .MemFinal],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 56 ∧ verseTotal .Hebrew v1_97 = 5008 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:31 (Pym 54, 4341). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Mem, .Alef, .Vav, .Tav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 54 ∧ verseTotal .Hebrew v1_98 = 4341 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:32 (Pym 51, 3691). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Mem, .Nun, .Shin, .He],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 51 ∧ verseTotal .Hebrew v1_99 = 3691 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:33 (Pym 64, 4532). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod],
    [.Bet, .Yod, .Nun, .He],
    [.Lamed, .Ayin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .He, .MemFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 64 ∧ verseTotal .Hebrew v1_100 = 4532 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:34 (Pym 55, 1925). -/
def v1_101 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Ayin, .Resh, .Kaf, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Lamed, .Ayin, .Dalet, .Resh],
    [.Bet, .Lamed, .Alef],
    [.Lamed, .Bet],
    [.Vav, .Lamed, .Bet]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 55 ∧ verseTotal .Hebrew v1_101 = 1925 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:35 (Pym 41, 3233). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Bet, .Tsadi, .Nun, .He],
    [.Vav, .Het, .Nun, .Yod, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 41 ∧ verseTotal .Hebrew v1_102 = 3233 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:36 (Pym 37, 2779). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Dalet, .Nun, .Yod],
    [.Ayin, .Resh, .Kaf, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 37 ∧ verseTotal .Hebrew v1_103 = 2779 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:37 (Pym 31, 1634). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Tsadi, .Alef, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Resh, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 31 ∧ verseTotal .Hebrew v1_104 = 1634 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:38 (Pym 61, 2935). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .He, .Gimel, .Dalet, .Yod],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Tsadi, .Bet, .Alef],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 61 ∧ verseTotal .Hebrew v1_105 = 2935 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:39 (Pym 91, 5281). -/
def v1_106 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Dalet, .Resh, .Yod],
    [.Mem, .Ayin, .Resh, .Kaf, .He],
    [.Bet, .Lamed, .Bet, .Bet],
    [.Shin, .Lamed, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Bet],
    [.Alef, .Het, .Dalet],
    [.Lamed, .He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 91 ∧ verseTotal .Hebrew v1_106 = 5281 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:40 (Pym 48, 2375). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 48 ∧ verseTotal .Hebrew v1_107 = 2375 := ⟨rfl, rfl⟩

/-- 1 Chronicles 12:41 (Pym 119, 6051). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.He, .Qof, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Zayin, .Bet, .Lamed, .Vav, .NunFinal],
    [.Vav, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Mem, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Het, .Mem, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Pe, .Resh, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.Qof, .Mem, .Het],
    [.Dalet, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Mem, .Vav, .Qof, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Het, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 119 ∧ verseTotal .Hebrew v1_108 = 6051 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:1 (Pym 33, 1597). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .TsadiFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Vav, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Gimel, .Yod, .Dalet]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 33 ∧ verseTotal .Hebrew v1_109 = 1597 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:2 (Pym 119, 5957). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Nun, .Pe, .Resh, .Tsadi, .He],
    [.Nun, .Shin, .Lamed, .Het, .He],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Mem, .Gimel, .Resh, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 119 ∧ verseTotal .Hebrew v1_110 = 5957 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:3 (Pym 40, 2005). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Nun, .He, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Alef, .Vav, .Lamed]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 40 ∧ verseTotal .Hebrew v1_111 = 2005 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:4 (Pym 38, 2387). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 38 ∧ verseTotal .Hebrew v1_112 = 2387 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:5 (Pym 67, 4605). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.Shin, .Yod, .Het, .Vav, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 67 ∧ verseTotal .Hebrew v1_113 = 4605 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:6 (Pym 86, 6365). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Lamed, .Tav, .He],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Kaf, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 86 ∧ verseTotal .Hebrew v1_114 = 6365 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:7 (Pym 58, 2382). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Gimel, .Lamed, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Dalet, .Bet],
    [.Vav, .Ayin, .Zayin, .Alef],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Nun, .He, .Gimel, .Yod, .MemFinal],
    [.Bet, .Ayin, .Gimel, .Lamed, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 58 ∧ verseTotal .Hebrew v1_115 = 2382 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:8 (Pym 77, 4865). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Shin, .Het, .Qof, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Zayin],
    [.Vav, .Bet, .Shin, .Yod, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 77 ∧ verseTotal .Hebrew v1_116 = 4865 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:9 (Pym 48, 2690). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Resh, .NunFinal],
    [.Kaf, .Yod, .Dalet, .NunFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Ayin, .Zayin, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Lamed, .Alef, .Het, .Zayin],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Tet, .Vav],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 48 ∧ verseTotal .Hebrew v1_117 = 2690 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:10 (Pym 52, 2831). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Zayin, .Alef],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 52 ∧ verseTotal .Hebrew v1_118 = 2831 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:11 (Pym 54, 2304). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Resh, .TsadiFinal],
    [.Bet, .Ayin, .Zayin, .Alef],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Pe, .Resh, .TsadiFinal],
    [.Ayin, .Zayin, .Alef],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 54 ∧ verseTotal .Hebrew v1_119 = 2304 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:12 (Pym 51, 1928). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Yod, .KafFinal],
    [.Alef, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 51 ∧ verseTotal .Hebrew v1_120 = 1928 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:13 (Pym 51, 2399). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Tet, .He, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.He, .Gimel, .Tav, .Yod]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 51 ∧ verseTotal .Hebrew v1_121 = 2399 := ⟨rfl, rfl⟩

/-- 1 Chronicles 13:14 (Pym 69, 4918). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 69 ∧ verseTotal .Hebrew v1_122 = 4918 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:1 (Pym 62, 4126). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Yod, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Resh],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Shin, .Yod],
    [.Qof, .Yod, .Resh],
    [.Vav, .Het, .Resh, .Shin, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 62 ∧ verseTotal .Hebrew v1_123 = 4126 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:2 (Pym 60, 3417). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Tav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 60 ∧ verseTotal .Hebrew v1_124 = 3417 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:3 (Pym 43, 1942). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 43 ∧ verseTotal .Hebrew v1_125 = 1942 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:4 (Pym 47, 3652). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Yod, .Lamed, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Vav, .Shin, .Vav, .Bet, .Bet],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Shin, .Lamed, .Mem, .He]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 47 ∧ verseTotal .Hebrew v1_126 = 3652 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:5 (Pym 18, 805). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Vav, .Ayin],
    [.Vav, .Alef, .Lamed, .Pe, .Lamed, .Tet]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 18 ∧ verseTotal .Hebrew v1_127 = 805 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:6 (Pym 13, 379). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .He],
    [.Vav, .Nun, .Pe, .Gimel],
    [.Vav, .Yod, .Pe, .Yod, .Ayin]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 13 ∧ verseTotal .Hebrew v1_128 = 379 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:7 (Pym 21, 815). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Vav, .Bet, .Ayin, .Lamed, .Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .Tet]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 21 ∧ verseTotal .Hebrew v1_129 = 815 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:8 (Pym 77, 5216). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Mem, .Shin, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 77 ∧ verseTotal .Hebrew v1_130 = 5216 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:9 (Pym 25, 1829). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 25 ∧ verseTotal .Hebrew v1_131 = 1829 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:10 (Pym 66, 4099). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 66 ∧ verseTotal .Hebrew v1_132 = 4099 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:11 (Pym 87, 4311). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Bet, .Ayin, .Lamed],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Pe, .Resh, .TsadiFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod, .Bet, .Yod],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Kaf, .Pe, .Resh, .TsadiFinal],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Resh, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 87 ∧ verseTotal .Hebrew v1_133 = 4311 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:12 (Pym 34, 2119). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 34 ∧ verseTotal .Hebrew v1_134 = 2119 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:13 (Pym 25, 1735). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Yod, .Pe, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Bet, .Ayin, .Mem, .Qof]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 25 ∧ verseTotal .Hebrew v1_135 = 1735 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:14 (Pym 69, 2663). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .He],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.He, .Samekh, .Bet],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Mem, .Vav, .Lamed],
    [.He, .Bet, .Kaf, .Alef, .Yod, .MemFinal]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 69 ∧ verseTotal .Hebrew v1_136 = 2663 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:15 (Pym 74, 4644). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Tsadi, .Ayin, .Dalet, .He],
    [.Bet, .Resh, .Alef, .Shin, .Yod],
    [.He, .Bet, .Kaf, .Alef, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.Tav, .Tsadi, .Alef],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 74 ∧ verseTotal .Hebrew v1_137 = 4644 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:16 (Pym 51, 3001). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Zayin, .Resh, .He]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 51 ∧ verseTotal .Hebrew v1_138 = 3001 := ⟨rfl, rfl⟩

/-- 1 Chronicles 14:17 (Pym 42, 2470). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Het, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 42 ∧ verseTotal .Hebrew v1_139 = 2470 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:1 (Pym 45, 1927). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Kaf, .NunFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tet],
    [.Lamed, .Vav],
    [.Alef, .He, .Lamed]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 45 ∧ verseTotal .Hebrew v1_140 = 1927 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:2 (Pym 73, 4831). -/
def v1_141 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .MemFinal],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 73 ∧ verseTotal .Hebrew v1_141 = 4831 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:3 (Pym 58, 3854). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 58 ∧ verseTotal .Hebrew v1_142 = 3854 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:4 (Pym 26, 1398). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 26 ∧ verseTotal .Hebrew v1_143 = 1398 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:5 (Pym 30, 2053). -/
def v1_144 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Alef, .Vav, .Resh, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 30 ∧ verseTotal .Hebrew v1_144 = 2053 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:6 (Pym 31, 2580). -/
def v1_145 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Ayin, .Shin, .Yod, .He],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 31 ∧ verseTotal .Hebrew v1_145 = 2580 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:7 (Pym 30, 1956). -/
def v1_146 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Yod, .Vav, .Alef, .Lamed],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 30 ∧ verseTotal .Hebrew v1_146 = 1956 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:8 (Pym 28, 1805). -/
def v1_147 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Tsadi, .Pe, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Alef, .Tav, .Yod, .MemFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 28 ∧ verseTotal .Hebrew v1_147 = 1805 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:9 (Pym 28, 1412). -/
def v1_148 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 28 ∧ verseTotal .Hebrew v1_148 = 1412 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:10 (Pym 34, 1944). -/
def v1_149 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.He, .Shin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Alef, .He],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 34 ∧ verseTotal .Hebrew v1_149 = 1944 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:11 (Pym 67, 2873). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Tav, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef, .Vav, .Resh, .Yod, .Alef, .Lamed],
    [.Ayin, .Shin, .Yod, .He],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 67 ∧ verseTotal .Hebrew v1_150 = 2873 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:12 (Pym 77, 5555). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Lamed, .Vav]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 77 ∧ verseTotal .Hebrew v1_151 = 5555 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:13 (Pym 47, 2767). -/
def v1_152 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Mem],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He],
    [.Lamed, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .Shin, .Nun, .He, .Vav],
    [.Kaf, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 47 ∧ verseTotal .Hebrew v1_152 = 2767 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:14 (Pym 44, 2865). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 44 ∧ verseTotal .Hebrew v1_153 = 2865 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:15 (Pym 58, 3598). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Tav, .Pe, .MemFinal],
    [.Bet, .Mem, .Tet, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 58 ∧ verseTotal .Hebrew v1_154 = 3598 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:16 (Pym 84, 5649). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Resh, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh],
    [.Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .Ayin, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Lamed, .Shin, .Mem, .Het, .He]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 84 ∧ verseTotal .Hebrew v1_155 = 5649 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:17 (Pym 69, 3011). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Bet, .Resh, .Kaf, .Yod, .He, .Vav],
    [.Vav, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Vav, .Shin, .Yod, .He, .Vav]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 69 ∧ verseTotal .Hebrew v1_156 = 3011 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:18 (Pym 108, 4998). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Mem, .Shin, .Nun, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Vav, .Mem, .Tav, .Tav, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .He, .Vav],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 108 ∧ verseTotal .Hebrew v1_157 = 4998 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:19 (Pym 37, 3339). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Mem, .NunFinal],
    [.Alef, .Samekh, .PeFinal],
    [.Vav, .Alef, .Yod, .Tav, .NunFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Ayin]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 37 ∧ verseTotal .Hebrew v1_158 = 3339 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:20 (Pym 62, 2921). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 62 ∧ verseTotal .Hebrew v1_159 = 2921 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:21 (Pym 61, 3388). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav, .Tav, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Pe, .Lamed, .He, .Vav],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Ayin, .Zayin, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod, .Tav],
    [.Lamed, .Nun, .Tsadi, .Het]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 61 ∧ verseTotal .Hebrew v1_160 = 3388 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:22 (Pym 34, 1838). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Nun, .Nun, .Yod, .He, .Vav],
    [.Shin, .Resh],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Mem, .Shin, .Alef],
    [.Yod, .Samekh, .Resh],
    [.Bet, .Mem, .Shin, .Alef],
    [.Kaf, .Yod],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 34 ∧ verseTotal .Hebrew v1_161 = 1838 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:23 (Pym 22, 1342). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Kaf, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Qof, .Nun, .He],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 22 ∧ verseTotal .Hebrew v1_162 = 1342 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:24 (Pym 100, 5405). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Yod, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Nun, .Tav, .Nun, .Alef, .Lamed],
    [.Vav, .Ayin, .Mem, .Shin, .Yod],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod, .He, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Het, .Tsadi, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Het, .Yod, .He],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 100 ∧ verseTotal .Hebrew v1_163 = 5405 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:25 (Pym 70, 4376). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Shin, .Mem, .Het, .He]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 70 ∧ verseTotal .Hebrew v1_164 = 4376 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:26 (Pym 61, 3369). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Zayin, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 61 ∧ verseTotal .Hebrew v1_165 = 3369 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:27 (Pym 80, 4603). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Kaf, .Resh, .Bet, .Lamed],
    [.Bet, .Mem, .Ayin, .Yod, .Lamed],
    [.Bet, .Vav, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Nun, .Yod, .He],
    [.He, .Shin, .Resh],
    [.He, .Mem, .Shin, .Alef],
    [.He, .Mem, .Shin, .Resh, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Pe, .Vav, .Dalet],
    [.Bet, .Dalet]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 80 ∧ verseTotal .Hebrew v1_166 = 4603 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:28 (Pym 76, 6232). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Tav, .Resh, .Vav, .Ayin, .He],
    [.Vav, .Bet, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh],
    [.Vav, .Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Nun, .Resh, .Vav, .Tav]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 76 ∧ verseTotal .Hebrew v1_167 = 6232 := ⟨rfl, rfl⟩

/-- 1 Chronicles 15:29 (Pym 84, 5277). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef],
    [.Ayin, .Dalet],
    [.Ayin, .Yod, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Mem, .Yod, .Kaf, .Lamed],
    [.Bet, .Tav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Nun, .Shin, .Qof, .Pe, .He],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Resh, .Qof, .Dalet],
    [.Vav, .Mem, .Shin, .Het, .Qof],
    [.Vav, .Tav, .Bet, .Zayin],
    [.Lamed, .Vav],
    [.Bet, .Lamed, .Bet, .He]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 84 ∧ verseTotal .Hebrew v1_168 = 5277 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:1 (Pym 74, 3937). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Yod, .Gimel, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .He, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .He],
    [.Lamed, .Vav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Qof, .Resh, .Yod, .Bet, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 74 ∧ verseTotal .Hebrew v1_169 = 3937 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:2 (Pym 42, 2304). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .He, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 42 ∧ verseTotal .Hebrew v1_170 = 2304 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:3 (Pym 47, 3691). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Kaf, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Alef, .Shin, .Pe, .Resh],
    [.Vav, .Alef, .Shin, .Yod, .Shin, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 47 ∧ verseTotal .Hebrew v1_171 = 3691 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:4 (Pym 62, 3569). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Zayin, .Kaf, .Yod, .Resh],
    [.Vav, .Lamed, .He, .Vav, .Dalet, .Vav, .Tav],
    [.Vav, .Lamed, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 62 ∧ verseTotal .Hebrew v1_172 = 3569 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:5 (Pym 100, 5825). -/
def v1_173 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .PeFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Mem, .Shin, .Nun, .He, .Vav],
    [.Zayin, .Kaf, .Resh, .Yod, .He],
    [.Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Mem, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Mem, .Tav, .Tav, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Yod, .Alef, .Bet],
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Yod, .Ayin, .Yod, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Samekh, .PeFinal],
    [.Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Mem, .Shin, .Mem, .Yod, .Ayin]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 100 ∧ verseTotal .Hebrew v1_173 = 5825 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:6 (Pym 48, 2661). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 48 ∧ verseTotal .Hebrew v1_174 = 2661 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:7 (Pym 42, 1799). -/
def v1_175 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Zayin],
    [.Nun, .Tav, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Resh, .Alef, .Shin],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Samekh, .PeFinal],
    [.Vav, .Alef, .Het, .Yod, .Vav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 42 ∧ verseTotal .Hebrew v1_175 = 1799 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:8 (Pym 35, 1551). -/
def v1_176 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef, .Vav],
    [.Bet, .Shin, .Mem, .Vav],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Lamed, .Tav, .Yod, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 35 ∧ verseTotal .Hebrew v1_176 = 1551 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:9 (Pym 26, 1794). -/
def v1_177 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Zayin, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Yod, .Het, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 26 ∧ verseTotal .Hebrew v1_177 = 1794 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:10 (Pym 28, 2096). -/
def v1_178 : VerseOf .Hebrew := [
    [.He, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Yod, .Shin, .Mem, .Het],
    [.Lamed, .Bet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 28 ∧ verseTotal .Hebrew v1_178 = 2096 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:11 (Pym 24, 1633). -/
def v1_179 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Zayin, .Vav],
    [.Bet, .Qof, .Shin, .Vav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 24 ∧ verseTotal .Hebrew v1_179 = 1633 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:12 (Pym 32, 2768). -/
def v1_180 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Pe, .Yod, .He, .Vav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 32 ∧ verseTotal .Hebrew v1_180 = 2768 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:13 (Pym 25, 1380). -/
def v1_181 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Het, .Yod, .Resh, .Yod, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 25 ∧ verseTotal .Hebrew v1_181 = 1380 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:14 (Pym 26, 933). -/
def v1_182 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .Vav]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 26 ∧ verseTotal .Hebrew v1_182 = 933 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:15 (Pym 27, 1685). -/
def v1_183 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Alef, .Lamed, .PeFinal],
    [.Dalet, .Vav, .Resh]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 27 ∧ verseTotal .Hebrew v1_183 = 1685 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:16 (Pym 25, 2798). -/
def v1_184 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav, .Ayin, .Tav, .Vav],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 25 ∧ verseTotal .Hebrew v1_184 = 2798 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:17 (Pym 29, 1824). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Yod, .Dalet, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Het, .Qof],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 29 ∧ verseTotal .Hebrew v1_185 = 1824 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:18 (Pym 25, 1841). -/
def v1_186 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Het, .Bet, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 25 ∧ verseTotal .Hebrew v1_186 = 1841 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:19 (Pym 25, 1718). -/
def v1_187 : VerseOf .Hebrew := [
    [.Bet, .He, .Yod, .Vav, .Tav, .Kaf, .MemFinal],
    [.Mem, .Tav, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Vav, .Gimel, .Resh, .Yod, .MemFinal],
    [.Bet, .He]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 25 ∧ verseTotal .Hebrew v1_187 = 1718 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:20 (Pym 30, 1117). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Vav, .Mem, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Resh]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 30 ∧ verseTotal .Hebrew v1_188 = 1117 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:21 (Pym 30, 1330). -/
def v1_189 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Nun, .Yod, .Het],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Shin, .Qof, .MemFinal],
    [.Vav, .Yod, .Vav, .Kaf, .Het],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 30 ∧ verseTotal .Hebrew v1_189 = 1330 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:22 (Pym 25, 1668). -/
def v1_190 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Ayin, .Vav],
    [.Bet, .Mem, .Shin, .Yod, .Het, .Yod],
    [.Vav, .Bet, .Nun, .Bet, .Yod, .Alef, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Ayin, .Vav]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 25 ∧ verseTotal .Hebrew v1_190 = 1668 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:23 (Pym 34, 2401). -/
def v1_191 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Shin, .Vav, .Ayin, .Tav, .Vav]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 34 ∧ verseTotal .Hebrew v1_191 = 2401 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:24 (Pym 31, 1640). -/
def v1_192 : VerseOf .Hebrew := [
    [.Samekh, .Pe, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod, .Vav]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 31 ∧ verseTotal .Hebrew v1_192 = 1640 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:25 (Pym 35, 766). -/
def v1_193 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Mem, .He, .Lamed, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 35 ∧ verseTotal .Hebrew v1_193 = 766 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:26 (Pym 31, 1209). -/
def v1_194 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .He]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 31 ∧ verseTotal .Hebrew v1_194 = 1209 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:27 (Pym 24, 700). -/
def v1_195 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet],
    [.Vav, .He, .Dalet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Zayin],
    [.Vav, .Het, .Dalet, .Vav, .He],
    [.Bet, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 24 ∧ verseTotal .Hebrew v1_195 = 700 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:28 (Pym 33, 1247). -/
def v1_196 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Ayin, .Zayin]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 33 ∧ verseTotal .Hebrew v1_196 = 1247 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:29 (Pym 50, 2844). -/
def v1_197 : VerseOf .Hebrew := [
    [.He, .Bet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Shin, .Mem, .Vav],
    [.Shin, .Alef, .Vav],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Bet, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .He, .Dalet, .Resh, .Tav],
    [.Qof, .Dalet, .Shin]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 50 ∧ verseTotal .Hebrew v1_197 = 2844 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:30 (Pym 31, 2092). -/
def v1_198 : VerseOf .Hebrew := [
    [.Het, .Yod, .Lamed, .Vav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .PeFinal],
    [.Tav, .Kaf, .Vav, .NunFinal],
    [.Tav, .Bet, .Lamed],
    [.Bet, .Lamed],
    [.Tav, .Mem, .Vav, .Tet]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 31 ∧ verseTotal .Hebrew v1_198 = 2092 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:31 (Pym 36, 1934). -/
def v1_199 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Het, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Gimel, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 36 ∧ verseTotal .Hebrew v1_199 = 1934 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:32 (Pym 29, 1543). -/
def v1_200 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Ayin, .MemFinal],
    [.He, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Vav, .Alef, .Vav],
    [.Yod, .Ayin, .Lamed, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 29 ∧ verseTotal .Hebrew v1_200 = 1543 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:33 (Pym 38, 2170). -/
def v1_201 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Resh, .Nun, .Nun, .Vav],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Yod, .Ayin, .Resh],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Lamed, .Shin, .Pe, .Vav, .Tet],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 38 ∧ verseTotal .Hebrew v1_201 = 2170 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:34 (Pym 25, 408). -/
def v1_202 : VerseOf .Hebrew := [
    [.He, .Vav, .Dalet, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 25 ∧ verseTotal .Hebrew v1_202 = 408 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:35 (Pym 65, 4628). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.He, .Vav, .Shin, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Ayin, .Nun, .Vav],
    [.Vav, .Qof, .Bet, .Tsadi, .Nun, .Vav],
    [.Vav, .He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Lamed, .He, .Shin, .Tav, .Bet, .Het],
    [.Bet, .Tav, .He, .Lamed, .Tav, .KafFinal]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 65 ∧ verseTotal .Hebrew v1_203 = 4628 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:36 (Pym 54, 1953). -/
def v1_204 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal],
    [.Vav, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 54 ∧ verseTotal .Hebrew v1_204 = 1953 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:37 (Pym 62, 3904). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .Vav],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 62 ∧ verseTotal .Hebrew v1_205 = 3904 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:38 (Pym 48, 2642). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Het, .Yod, .He, .MemFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Dalet, .Yod, .Tav, .Vav, .NunFinal],
    [.Vav, .Het, .Samekh, .He],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 48 ∧ verseTotal .Hebrew v1_206 = 2642 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:39 (Pym 47, 2137). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 47 ∧ verseTotal .Hebrew v1_207 = 2137 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:40 (Pym 69, 5260). -/
def v1_208 : VerseOf .Hebrew := [
    [.Lamed, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Bet, .Qof, .Resh],
    [.Vav, .Lamed, .Ayin, .Resh, .Bet],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 69 ∧ verseTotal .Hebrew v1_208 = 5260 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:41 (Pym 60, 3910). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.He, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Vav, .Shin, .Alef, .Resh],
    [.He, .Bet, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Bet, .Vav],
    [.Bet, .Shin, .Mem, .Vav, .Tav],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 60 ∧ verseTotal .Hebrew v1_209 = 3910 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:42 (Pym 64, 4509). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .He, .MemFinal],
    [.He, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Het, .Tsadi, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Yod, .Ayin, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Shin, .Yod, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Lamed, .Shin, .Ayin, .Resh]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 64 ∧ verseTotal .Hebrew v1_210 = 4509 := ⟨rfl, rfl⟩

/-- 1 Chronicles 16:43 (Pym 36, 2169). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Samekh, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 36 ∧ verseTotal .Hebrew v1_211 = 2169 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:1 (Pym 82, 5729). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Het, .Tav],
    [.Yod, .Resh, .Yod, .Ayin, .Vav, .Tav]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 82 ∧ verseTotal .Hebrew v1_212 = 5729 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:2 (Pym 38, 2045). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 38 ∧ verseTotal .Hebrew v1_213 = 2045 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:3 (Pym 34, 1250). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 34 ∧ verseTotal .Hebrew v1_214 = 1250 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:4 (Pym 45, 3213). -/
def v1_215 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Alef, .Tav, .He],
    [.Tav, .Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Bet, .Tav]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 45 ∧ verseTotal .Hebrew v1_215 = 3213 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:5 (Pym 64, 4094). -/
def v1_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Mem, .Alef, .He, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Vav, .Mem, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 64 ∧ verseTotal .Hebrew v1_216 = 4094 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:6 (Pym 86, 8030). -/
def v1_217 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Het, .Dalet],
    [.Shin, .Pe, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 86 ∧ verseTotal .Hebrew v1_217 = 8030 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:7 (Pym 78, 4627). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Nun, .Vav, .He],
    [.Mem, .NunFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 78 ∧ verseTotal .Hebrew v1_218 = 4627 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:8 (Pym 66, 4940). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .Kaf, .Tav],
    [.Vav, .Alef, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Shin, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 66 ∧ verseTotal .Hebrew v1_219 = 4940 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:9 (Pym 77, 5661). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod, .He, .Vav],
    [.Vav, .Shin, .Kaf, .NunFinal],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Gimel, .Zayin],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .Yod, .Pe, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .Nun, .He]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 77 ∧ verseTotal .Hebrew v1_220 = 5661 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:10 (Pym 67, 4079). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Gimel, .Dalet],
    [.Lamed, .KafFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Yod, .Bet, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 67 ∧ verseTotal .Hebrew v1_221 = 4079 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:11 (Pym 72, 4813). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Qof, .Yod, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 72 ∧ verseTotal .Hebrew v1_222 = 4813 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:12 (Pym 30, 1775). -/
def v1_223 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Yod, .Tav],
    [.Vav, .Kaf, .Nun, .Nun, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 30 ∧ verseTotal .Hebrew v1_223 = 1775 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:13 (Pym 63, 2830). -/
def v1_224 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Bet],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Het, .Samekh, .Dalet, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Mem, .Ayin, .Mem, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Samekh, .Yod, .Resh, .Vav, .Tav, .Yod],
    [.Mem, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 63 ∧ verseTotal .Hebrew v1_224 = 2830 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:14 (Pym 48, 2178). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Dalet, .Tav, .Yod, .He, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .Yod],
    [.Vav, .Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Yod],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Samekh, .Alef, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 48 ∧ verseTotal .Hebrew v1_225 = 2178 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:15 (Pym 39, 1372). -/
def v1_226 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Kaf, .Kaf, .Lamed],
    [.He, .Het, .Zayin, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 39 ∧ verseTotal .Hebrew v1_226 = 1372 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:16 (Pym 64, 2267). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod],
    [.Bet, .Yod, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Alef, .Tav, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.He, .Lamed, .MemFinal]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 64 ∧ verseTotal .Hebrew v1_227 = 2267 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:17 (Pym 68, 4440). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Tet, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Nun, .Yod],
    [.Kaf, .Tav, .Vav, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Mem, .Ayin, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 68 ∧ verseTotal .Hebrew v1_228 = 4440 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:18 (Pym 43, 2328). -/
def v1_229 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Vav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 43 ∧ verseTotal .Hebrew v1_229 = 2328 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:19 (Pym 51, 3195). -/
def v1_230 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Bet, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .He, .Dalet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Dalet, .Lamed, .Vav, .Tav]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 51 ∧ verseTotal .Hebrew v1_230 = 3195 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:20 (Pym 43, 1934). -/
def v1_231 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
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
theorem v1_231_pair : verseCount .Hebrew v1_231 = 43 ∧ verseTotal .Hebrew v1_231 = 1934 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:21 (Pym 90, 6574). -/
def v1_232 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.Kaf, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Dalet, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Ayin, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Nun, .Resh, .Alef, .Vav, .Tav],
    [.Lamed, .Gimel, .Resh, .Shin],
    [.Mem, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 90 ∧ verseTotal .Hebrew v1_232 = 6574 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:22 (Pym 46, 3392). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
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
theorem v1_233_pair : verseCount .Hebrew v1_233 = 46 ∧ verseTotal .Hebrew v1_233 = 3392 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:23 (Pym 54, 4374). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Alef, .Mem, .NunFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 54 ∧ verseTotal .Hebrew v1_234 = 4374 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:24 (Pym 73, 3634). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .NunFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Shin, .Mem, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 73 ∧ verseTotal .Hebrew v1_235 = 3634 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:25 (Pym 54, 3578). -/
def v1_236 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Mem, .Tsadi, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 54 ∧ verseTotal .Hebrew v1_236 = 3578 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:26 (Pym 40, 2264). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.He, .Tet, .Vav, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 40 ∧ verseTotal .Hebrew v1_237 = 2264 := ⟨rfl, rfl⟩

/-- 1 Chronicles 17:27 (Pym 60, 4429). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Vav, .Alef, .Lamed, .Tav],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Vav, .Mem, .Bet, .Resh, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 60 ∧ verseTotal .Hebrew v1_238 = 4429 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:1 (Pym 55, 4162). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Yod, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Gimel, .Tav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Mem, .Yod, .Dalet],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 55 ∧ verseTotal .Hebrew v1_239 = 4162 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:2 (Pym 36, 1216). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Nun, .Shin, .Alef, .Yod],
    [.Mem, .Nun, .Het, .He]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 36 ∧ verseTotal .Hebrew v1_240 = 1216 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:3 (Pym 46, 2949). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Het, .Mem, .Tav, .He],
    [.Bet, .Lamed, .Kaf, .Tav, .Vav],
    [.Lamed, .He, .Tsadi, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Nun, .He, .Resh],
    [.Pe, .Resh, .Tav]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 46 ∧ verseTotal .Hebrew v1_241 = 2949 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:4 (Pym 82, 5537). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Yod, .Ayin, .Qof, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Vav, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Alef, .He],
    [.Resh, .Kaf, .Bet]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 82 ∧ verseTotal .Hebrew v1_242 = 5537 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:5 (Pym 58, 3481). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Resh, .MemFinal],
    [.Dalet, .Resh, .Mem, .Shin, .Qof],
    [.Lamed, .Ayin, .Zayin, .Vav, .Resh],
    [.Lamed, .He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He],
    [.Vav, .Yod, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 58 ∧ verseTotal .Hebrew v1_243 = 3481 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:6 (Pym 65, 3263). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Alef, .Resh, .MemFinal],
    [.Dalet, .Resh, .Mem, .Shin, .Qof],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 65 ∧ verseTotal .Hebrew v1_244 = 3263 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:7 (Pym 48, 2570). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Tet, .Yod],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 48 ∧ verseTotal .Hebrew v1_245 = 2570 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:8 (Pym 76, 6112). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tet, .Bet, .Het, .Tav],
    [.Vav, .Mem, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Nun, .Het, .Shin, .Tav],
    [.Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .He],
    [.Ayin, .Shin, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Alef, .Tav],
    [.Yod, .MemFinal],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Mem, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 76 ∧ verseTotal .Hebrew v1_246 = 6112 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:9 (Pym 43, 2506). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Tav, .Ayin, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Mem, .Tav],
    [.Kaf, .Yod],
    [.He, .Kaf, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Vav, .Bet, .He]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 43 ∧ verseTotal .Hebrew v1_247 = 2506 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:10 (Pym 105, 6070). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Dalet, .Vav, .Resh, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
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
    [.Tav, .Ayin, .Vav],
    [.He, .Yod, .He],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 105 ∧ verseTotal .Hebrew v1_248 = 6070 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:11 (Pym 82, 4036). -/
def v1_249 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Qof, .Dalet, .Yod, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Mem, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Mem, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Mem, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Mem, .Lamed, .Qof]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 82 ∧ verseTotal .Hebrew v1_249 = 4036 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:12 (Pym 40, 2345). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Shin, .Yod],
    [.Bet, .NunFinal],
    [.Tsadi, .Resh, .Vav, .Yod, .He],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Gimel, .Yod, .Alef],
    [.He, .Mem, .Lamed, .Het],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 40 ∧ verseTotal .Hebrew v1_250 = 2345 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:13 (Pym 60, 2380). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Nun, .Tsadi, .Yod, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 60 ∧ verseTotal .Hebrew v1_251 = 2380 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:14 (Pym 40, 2057). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 40 ∧ verseTotal .Hebrew v1_252 = 2057 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:15 (Pym 38, 1390). -/
def v1_253 : VerseOf .Hebrew := [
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
theorem v1_253_pair : verseCount .Hebrew v1_253 = 38 ∧ verseTotal .Hebrew v1_253 = 1390 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:16 (Pym 41, 2152). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Shin, .Alef],
    [.Samekh, .Vav, .Pe, .Resh]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 41 ∧ verseTotal .Hebrew v1_254 = 2152 := ⟨rfl, rfl⟩

/-- 1 Chronicles 18:17 (Pym 49, 2339). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Dalet, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Resh, .Tav, .Yod],
    [.Vav, .He, .Pe, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 49 ∧ verseTotal .Hebrew v1_255 = 2339 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:1 (Pym 40, 2440). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Nun, .Het, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 40 ∧ verseTotal .Hebrew v1_256 = 2440 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:2 (Pym 104, 3715). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Nun, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Lamed, .Nun, .Het, .Mem, .Vav]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 104 ∧ verseTotal .Hebrew v1_257 = 3715 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:3 (Pym 93, 3964). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Lamed, .Het, .Nun, .Vav, .NunFinal],
    [.He, .Mem, .Kaf, .Bet, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .Het, .Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Lamed, .Het, .Qof, .Resh],
    [.Vav, .Lamed, .He, .Pe, .KafFinal],
    [.Vav, .Lamed, .Resh, .Gimel, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 93 ∧ verseTotal .Hebrew v1_258 = 3964 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:4 (Pym 55, 3066). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Gimel, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Mem, .Dalet, .Vav, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Tsadi, .Yod],
    [.Ayin, .Dalet],
    [.He, .Mem, .Pe, .Shin, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 55 ∧ verseTotal .Hebrew v1_259 = 3066 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:5 (Pym 91, 5062). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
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
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Mem, .Het],
    [.Zayin, .Qof, .Nun, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 91 ∧ verseTotal .Hebrew v1_260 = 5062 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:6 (Pym 94, 5282). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Tav, .Bet, .Alef, .Shin, .Vav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Kaf, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Mem, .Tsadi, .Vav, .Bet, .He],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 94 ∧ verseTotal .Hebrew v1_261 = 5282 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:7 (Pym 90, 4497). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Yod, .Dalet, .Bet, .Alef],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Mem, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 90 ∧ verseTotal .Hebrew v1_262 = 4497 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:8 (Pym 35, 2040). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 35 ∧ verseTotal .Hebrew v1_263 = 2040 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:9 (Pym 51, 2597). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Pe, .Tav, .Het],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 51 ∧ verseTotal .Hebrew v1_264 = 2597 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:10 (Pym 67, 3755). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Het, .Vav, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 67 ∧ verseTotal .Hebrew v1_265 = 3755 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:11 (Pym 41, 3257). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Bet, .Shin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Resh, .Kaf, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 41 ∧ verseTotal .Hebrew v1_266 = 3257 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:12 (Pym 57, 3799). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Tav, .Het, .Zayin, .Qof],
    [.Mem, .Mem, .Nun, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Lamed, .Tav, .Shin, .Vav, .Ayin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Yod, .Het, .Zayin, .Qof, .Vav],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .He, .Vav, .Shin, .Ayin, .Tav, .Yod, .KafFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 57 ∧ verseTotal .Hebrew v1_267 = 3799 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:13 (Pym 49, 1984). -/
def v1_268 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof],
    [.Vav, .Nun, .Tav, .Het, .Zayin, .Qof, .He],
    [.Bet, .Ayin, .Dalet],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Ayin, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .He]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 49 ∧ verseTotal .Hebrew v1_268 = 1984 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:14 (Pym 42, 1964). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 42 ∧ verseTotal .Hebrew v1_269 = 1964 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:15 (Pym 64, 2505). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Samekh],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Shin, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 64 ∧ verseTotal .Hebrew v1_270 = 2505 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:16 (Pym 79, 5193). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Resh, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Nun, .He, .Resh],
    [.Vav, .Shin, .Vav, .Pe, .KafFinal],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 79 ∧ verseTotal .Hebrew v1_271 = 5193 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:17 (Pym 81, 3901). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 81 ∧ verseTotal .Hebrew v1_272 = 3901 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:18 (Pym 76, 5662). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh],
    [.Alef, .Resh, .MemFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Alef, .Resh, .MemFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Pe, .KafFinal],
    [.Shin, .Resh],
    [.He, .Tsadi, .Bet, .Alef],
    [.He, .Mem, .Yod, .Tav]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 76 ∧ verseTotal .Hebrew v1_273 = 5662 := ⟨rfl, rfl⟩

/-- 1 Chronicles 19:19 (Pym 77, 3534). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Dalet, .Dalet, .Ayin, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Nun, .Gimel, .Pe, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Mem, .Vav],
    [.Ayin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .He, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 77 ∧ verseTotal .Hebrew v1_274 = 3534 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:1 (Pym 109, 8231). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Tav, .Shin, .Vav, .Bet, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Lamed, .Ayin, .Tav],
    [.Tsadi, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Het, .Yod, .Lamed],
    [.He, .Tsadi, .Bet, .Alef],
    [.Vav, .Yod, .Shin, .Het, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Alef, .Tav],
    [.Resh, .Bet, .He],
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Resh, .Bet, .He],
    [.Vav, .Yod, .He, .Resh, .Samekh, .He]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 109 ∧ verseTotal .Hebrew v1_275 = 8231 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:2 (Pym 84, 5328). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Tet, .Resh, .Tav],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .He],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Vav, .Bet, .He],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Qof, .Resh, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 84 ∧ verseTotal .Hebrew v1_276 = 5328 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:3 (Pym 88, 5307). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Vav, .Yod, .Shin, .Resh],
    [.Bet, .Mem, .Gimel, .Resh, .He],
    [.Vav, .Bet, .Het, .Resh, .Yod, .Tsadi, .Yod],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Bet, .Mem, .Gimel, .Resh, .Vav, .Tav],
    [.Vav, .Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 88 ∧ verseTotal .Hebrew v1_277 = 5307 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:4 (Pym 68, 4141). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Zayin, .Resh],
    [.Ayin, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Zayin],
    [.He, .Kaf, .He],
    [.Samekh, .Bet, .Kaf, .Yod],
    [.He, .Het, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Yod],
    [.Mem, .Yod, .Lamed, .Dalet, .Yod],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Ayin, .Vav]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 68 ∧ verseTotal .Hebrew v1_278 = 4141 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:5 (Pym 69, 4977). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Lamed, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .Yod],
    [.Alef, .Het, .Yod],
    [.Gimel, .Lamed, .Yod, .Tav],
    [.He, .Gimel, .Tav, .Yod],
    [.Vav, .Ayin, .TsadiFinal],
    [.Het, .Nun, .Yod, .Tav, .Vav],
    [.Kaf, .Mem, .Nun, .Vav, .Resh],
    [.Alef, .Resh, .Gimel, .Yod, .MemFinal]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 69 ∧ verseTotal .Hebrew v1_279 = 4977 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:6 (Pym 63, 4577). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Bet, .Gimel, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .He],
    [.Vav, .Alef, .Tsadi, .Bet, .Ayin, .Tav, .Yod, .Vav],
    [.Shin, .Shin],
    [.Vav, .Shin, .Shin],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .He, .Resh, .Pe, .Alef]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 63 ∧ verseTotal .Hebrew v1_280 = 4577 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:7 (Pym 36, 2320). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Alef],
    [.Alef, .Het, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 36 ∧ verseTotal .Hebrew v1_281 = 2320 := ⟨rfl, rfl⟩

/-- 1 Chronicles 20:8 (Pym 36, 1134). -/
def v1_282 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Nun, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .Resh, .Pe, .Alef],
    [.Bet, .Gimel, .Tav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 36 ∧ verseTotal .Hebrew v1_282 = 1134 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:1 (Pym 37, 3499). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Shin, .Tet, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 37 ∧ verseTotal .Hebrew v1_283 = 3499 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:2 (Pym 71, 4064). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.Dalet, .NunFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 71 ∧ verseTotal .Hebrew v1_284 = 4064 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:3 (Pym 90, 3574). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Alef, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .He, .MemFinal],
    [.Mem, .Alef, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Lamed, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Bet, .Qof, .Shin],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Shin, .Mem, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 90 ∧ verseTotal .Hebrew v1_285 = 3574 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:4 (Pym 49, 2336). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Ayin, .Lamed],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 49 ∧ verseTotal .Hebrew v1_286 = 2336 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:5 (Pym 94, 5874). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .Vav, .Alef, .Bet],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Mem, .Pe, .Qof, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Lamed, .PeFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 94 ∧ verseTotal .Hebrew v1_287 = 5874 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:6 (Pym 39, 2166). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Vav, .Yod],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Alef],
    [.Pe, .Qof, .Dalet],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Ayin, .Bet],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Alef, .Bet]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 39 ∧ verseTotal .Hebrew v1_288 = 2166 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:7 (Pym 34, 1825). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 34 ∧ verseTotal .Hebrew v1_289 = 1825 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:8 (Pym 73, 4879). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Ayin, .Bet, .Resh],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Vav, .NunFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Samekh, .Kaf, .Lamed, .Tav, .Yod],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 73 ∧ verseTotal .Hebrew v1_290 = 4879 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:9 (Pym 24, 601). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet],
    [.Het, .Zayin, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 24 ∧ verseTotal .Hebrew v1_291 = 601 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:10 (Pym 59, 3372). -/
def v1_292 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tet, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Het, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Tav],
    [.Mem, .He, .Nun, .He],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 59 ∧ verseTotal .Hebrew v1_292 = 3372 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:11 (Pym 33, 848). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Gimel, .Dalet],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Bet, .Lamed],
    [.Lamed, .KafFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 33 ∧ verseTotal .Hebrew v1_293 = 848 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:12 (Pym 125, 9549). -/
def v1_294 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Nun, .Samekh, .Pe, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Tsadi, .Resh, .Yod, .KafFinal],
    [.Vav, .Het, .Resh, .Bet],
    [.Alef, .Vav, .Yod, .Bet, .KafFinal],
    [.Lamed, .Mem, .Shin, .Gimel, .Tav],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Shin, .Het, .Yod, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Tav, .He],
    [.Resh, .Alef, .He],
    [.Mem, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Het, .Yod],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 125 ∧ verseTotal .Hebrew v1_294 = 9549 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:13 (Pym 59, 1703). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Gimel, .Dalet],
    [.Tsadi, .Resh],
    [.Lamed, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Pe, .Lamed, .He],
    [.Nun, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Resh, .Het, .Mem, .Yod, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Alef, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Pe, .Lamed]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 59 ∧ verseTotal .Hebrew v1_295 = 1703 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:14 (Pym 38, 2792). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 38 ∧ verseTotal .Hebrew v1_296 = 2792 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:15 (Pym 108, 6516). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Lamed, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .He, .Shin, .Het, .Yod, .Tav, .He],
    [.Vav, .Kaf, .He, .Shin, .Het, .Yod, .Tav],
    [.Resh, .Alef, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Resh, .Bet],
    [.Ayin, .Tav, .He],
    [.He, .Resh, .PeFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .MemFinal],
    [.Gimel, .Resh, .NunFinal],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 108 ∧ verseTotal .Hebrew v1_297 = 6516 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:16 (Pym 107, 5264). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Shin, .Lamed, .Vav, .Pe, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Kaf, .Samekh, .Yod, .MemFinal],
    [.Bet, .Shin, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 107 ∧ verseTotal .Hebrew v1_298 = 5264 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:17 (Pym 112, 5722). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Lamed, .Alef],
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .He, .Resh, .Ayin],
    [.He, .Resh, .Ayin, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Yod],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Bet, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Lamed, .Mem, .Gimel, .Pe, .He]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 112 ∧ verseTotal .Hebrew v1_299 = 5722 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:18 (Pym 62, 1837). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.He, .Yod, .Bet, .Samekh, .Yod]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 62 ∧ verseTotal .Hebrew v1_300 = 1837 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:19 (Pym 27, 1430). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Gimel, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 27 ∧ verseTotal .Hebrew v1_301 = 1430 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:20 (Pym 50, 3375). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Tav, .Het, .Bet, .Alef, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Nun, .NunFinal],
    [.Dalet, .Shin],
    [.Het, .Tet, .Yod, .MemFinal]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 50 ∧ verseTotal .Hebrew v1_302 = 3375 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:21 (Pym 61, 3054). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Ayin, .Dalet],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .Yod, .Bet, .Tet],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 61 ∧ verseTotal .Hebrew v1_303 = 3054 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:22 (Pym 73, 3625). -/
def v1_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Gimel, .Resh, .NunFinal],
    [.Vav, .Alef, .Bet, .Nun, .He],
    [.Bet, .Vav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Lamed, .Alef],
    [.Tav, .Nun, .He, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Tav, .Ayin, .Tsadi, .Resh],
    [.He, .Mem, .Gimel, .Pe, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 73 ∧ verseTotal .Hebrew v1_304 = 3625 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:23 (Pym 88, 5072). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.Alef, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.He, .Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .He, .Mem, .Vav, .Resh, .Gimel, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Tet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.He, .Kaf, .Lamed],
    [.Nun, .Tav, .Tav, .Yod]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 88 ∧ verseTotal .Hebrew v1_305 = 5072 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:24 (Pym 66, 3008). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef, .Resh, .Nun, .NunFinal],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Qof, .Nun, .He],
    [.Alef, .Qof, .Nun, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Lamed, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Het, .Nun, .MemFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 66 ∧ verseTotal .Hebrew v1_306 = 3008 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:25 (Pym 35, 2980). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Alef, .Resh, .Nun, .NunFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 35 ∧ verseTotal .Hebrew v1_307 = 2980 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:26 (Pym 70, 3169). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Nun, .He, .Vav],
    [.Bet, .Alef, .Shin],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 70 ∧ verseTotal .Hebrew v1_308 = 3169 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:27 (Pym 28, 1078). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Alef, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Het, .Resh, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Dalet, .Nun, .He]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 28 ∧ verseTotal .Hebrew v1_309 = 1078 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:28 (Pym 47, 2335). -/
def v1_310 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Resh, .Alef, .Vav, .Tav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.Alef, .Resh, .Nun, .NunFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Shin, .MemFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 47 ∧ verseTotal .Hebrew v1_310 = 2335 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:29 (Pym 50, 2765). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Bet, .Mem, .He],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 50 ∧ verseTotal .Hebrew v1_311 = 2765 := ⟨rfl, rfl⟩

/-- 1 Chronicles 21:30 (Pym 49, 2456). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Ayin, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 49 ∧ verseTotal .Hebrew v1_312 = 2456 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:1 (Pym 44, 1615). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Zayin, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Zayin, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 44 ∧ verseTotal .Hebrew v1_313 = 1615 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:2 (Pym 70, 4331). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Nun, .Vav, .Samekh],
    [.Alef, .Tav],
    [.He, .Gimel, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Het, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Lamed, .Het, .Tsadi, .Vav, .Bet],
    [.Alef, .Bet, .Nun, .Yod],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 70 ∧ verseTotal .Hebrew v1_314 = 4331 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:3 (Pym 58, 4720). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Lamed, .Resh, .Bet],
    [.Lamed, .Mem, .Samekh, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.He, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Het, .Bet, .Resh, .Vav, .Tav],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.Lamed, .Resh, .Bet],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Qof, .Lamed]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 58 ∧ verseTotal .Hebrew v1_315 = 4720 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:4 (Pym 53, 2233). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.He, .Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Lamed, .Dalet, .Vav, .Yod, .Dalet]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 53 ∧ verseTotal .Hebrew v1_316 = 2233 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:5 (Pym 95, 5894). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Yod],
    [.Nun, .Ayin, .Resh],
    [.Vav, .Resh, .KafFinal],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Kaf, .Yod, .Nun, .He],
    [.Nun, .Alef],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Kaf, .NunFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Resh, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 95 ∧ verseTotal .Hebrew v1_317 = 5894 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:6 (Pym 41, 2446). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav, .He, .Vav],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 41 ∧ verseTotal .Hebrew v1_318 = 2446 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:7 (Pym 48, 2321). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Alef, .Nun, .Yod],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Lamed, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 48 ∧ verseTotal .Hebrew v1_319 = 2321 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:8 (Pym 78, 6395). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Dalet, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Shin, .Pe, .Kaf, .Tav],
    [.Vav, .Mem, .Lamed, .Het, .Mem, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Pe, .Kaf, .Tav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 78 ∧ verseTotal .Hebrew v1_320 = 6395 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:9 (Pym 86, 4212). -/
def v1_321 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Nun, .Vav, .Het, .He],
    [.Vav, .He, .Nun, .Het, .Vav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Vav, .Yod, .Bet, .Yod, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Mem, .He],
    [.Yod, .He, .Yod, .He],
    [.Shin, .Mem, .Vav],
    [.Vav, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Shin, .Qof, .Tet],
    [.Alef, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 86 ∧ verseTotal .Hebrew v1_321 = 4212 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:10 (Pym 66, 3128). -/
def v1_322 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Bet],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 66 ∧ verseTotal .Hebrew v1_322 = 3128 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:11 (Pym 50, 3086). -/
def v1_323 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Het, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 50 ∧ verseTotal .Hebrew v1_323 = 3086 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:12 (Pym 52, 3834). -/
def v1_324 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Kaf, .Lamed],
    [.Vav, .Bet, .Yod, .Nun, .He],
    [.Vav, .Yod, .Tsadi, .Vav, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Shin, .Mem, .Vav, .Resh],
    [.Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 52 ∧ verseTotal .Hebrew v1_324 = 3834 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:13 (Pym 77, 7548). -/
def v1_325 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Mem, .Vav, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 77 ∧ verseTotal .Hebrew v1_325 = 7548 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:14 (Pym 111, 5791). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Bet, .Ayin, .Nun, .Yod, .Yod],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .He, .Bet],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Lamed, .Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Qof, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Resh, .Bet],
    [.He, .Yod, .He],
    [.Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Vav, .Samekh, .Yod, .PeFinal]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 111 ∧ verseTotal .Hebrew v1_326 = 5791 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:15 (Pym 45, 2009). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Resh, .Bet],
    [.Ayin, .Shin, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Het, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Vav, .Het, .Resh, .Shin, .Yod],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Ayin, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Kaf, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 45 ∧ verseTotal .Hebrew v1_327 = 2009 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:16 (Pym 45, 2458). -/
def v1_328 : VerseOf .Hebrew := [
    [.Lamed, .Zayin, .He, .Bet],
    [.Lamed, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Nun, .Het, .Shin, .Tav],
    [.Vav, .Lamed, .Bet, .Resh, .Zayin, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 45 ∧ verseTotal .Hebrew v1_328 = 2458 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:17 (Pym 31, 2037). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 31 ∧ verseTotal .Hebrew v1_329 = 2037 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:18 (Pym 75, 3363). -/
def v1_330 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Yod, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Kaf, .Bet, .Shin, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 75 ∧ verseTotal .Hebrew v1_330 = 3363 := ⟨rfl, rfl⟩

/-- 1 Chronicles 22:19 (Pym 106, 6262). -/
def v1_331 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Vav, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Qof, .Dalet, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Nun, .Bet, .Nun, .He],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 106 ∧ verseTotal .Hebrew v1_331 = 6262 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:1 (Pym 37, 2246). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Vav, .Yod, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Mem, .He],
    [.Bet, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 37 ∧ verseTotal .Hebrew v1_332 = 2246 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:2 (Pym 30, 1892). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 30 ∧ verseTotal .Hebrew v1_333 = 1892 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:3 (Pym 63, 4201). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .He],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 63 ∧ verseTotal .Hebrew v1_334 = 4201 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:4 (Pym 56, 4469). -/
def v1_335 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Lamed, .He],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Ayin, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Shin, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 56 ∧ verseTotal .Hebrew v1_335 = 4469 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:5 (Pym 55, 3999). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Mem, .He, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .He, .Lamed, .Lamed]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 55 ∧ verseTotal .Hebrew v1_336 = 3999 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:6 (Pym 37, 2490). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 37 ∧ verseTotal .Hebrew v1_337 = 2490 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:7 (Pym 15, 1173). -/
def v1_338 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Resh, .Shin, .Nun, .Yod],
    [.Lamed, .Ayin, .Dalet, .NunFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Yod]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 15 ∧ verseTotal .Hebrew v1_338 = 1173 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:8 (Pym 29, 1922). -/
def v1_339 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Lamed, .Ayin, .Dalet, .NunFinal],
    [.He, .Resh, .Alef, .Shin],
    [.Yod, .Het, .Yod, .Alef, .Lamed],
    [.Vav, .Zayin, .Tav, .MemFinal],
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 29 ∧ verseTotal .Hebrew v1_339 = 1922 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:9 (Pym 43, 3361). -/
def v1_340 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .He, .Resh, .NunFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Lamed, .Ayin, .Dalet, .NunFinal]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 43 ∧ verseTotal .Hebrew v1_340 = 3361 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:10 (Pym 41, 2455). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Yod, .Het, .Tav],
    [.Zayin, .Yod, .Nun, .Alef],
    [.Vav, .Yod, .Ayin, .Vav, .Shin],
    [.Vav, .Bet, .Resh, .Yod, .Ayin, .He],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 41 ∧ verseTotal .Hebrew v1_341 = 2455 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:11 (Pym 60, 3496). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Het, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Zayin, .Yod, .Zayin, .He],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Vav, .Shin],
    [.Vav, .Bet, .Resh, .Yod, .Ayin, .He],
    [.Lamed, .Alef],
    [.He, .Resh, .Bet, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Lamed, .Pe, .Qof, .Dalet, .He],
    [.Alef, .Het, .Tav]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 60 ∧ verseTotal .Hebrew v1_342 = 3496 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:12 (Pym 30, 1890). -/
def v1_343 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Yod, .Tsadi, .He, .Resh],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 30 ∧ verseTotal .Hebrew v1_343 = 1890 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:13 (Pym 87, 5258). -/
def v1_344 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Shin, .He],
    [.Vav, .Yod, .Bet, .Dalet, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .He, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Qof, .Dalet, .Shin],
    [.Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .He, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Bet, .Resh, .KafFinal],
    [.Bet, .Shin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 87 ∧ verseTotal .Hebrew v1_344 = 5258 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:14 (Pym 31, 1600). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod, .Vav],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Bet, .Tet],
    [.He, .Lamed, .Vav, .Yod]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 31 ∧ verseTotal .Hebrew v1_345 = 1600 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:15 (Pym 17, 1274). -/
def v1_346 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Vav, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 17 ∧ verseTotal .Hebrew v1_346 = 1274 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:16 (Pym 17, 1456). -/
def v1_347 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Shin, .Bet, .Vav, .Alef, .Lamed],
    [.He, .Resh, .Alef, .Shin]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 17 ∧ verseTotal .Hebrew v1_347 = 1456 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:17 (Pym 62, 2590). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Resh, .Het, .Bet, .Yod, .He],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Het, .Bet, .Yod, .He],
    [.Resh, .Bet, .Vav],
    [.Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 62 ∧ verseTotal .Hebrew v1_348 = 2590 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:18 (Pym 16, 1653). -/
def v1_349 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Yod, .Tsadi, .He, .Resh],
    [.Shin, .Lamed, .Mem, .Yod, .Tav],
    [.He, .Resh, .Alef, .Shin]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 16 ∧ verseTotal .Hebrew v1_349 = 1653 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:19 (Pym 50, 2970). -/
def v1_350 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Yod, .Resh, .Yod, .He, .Vav],
    [.He, .Resh, .Alef, .Shin],
    [.Alef, .Mem, .Resh, .Yod, .He],
    [.He, .Shin, .Nun, .Yod],
    [.Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Yod, .Qof, .Mem, .Ayin, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 50 ∧ verseTotal .Hebrew v1_350 = 2970 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:20 (Pym 25, 1457). -/
def v1_351 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Mem, .Yod, .Kaf, .He],
    [.He, .Resh, .Alef, .Shin],
    [.Vav, .Yod, .Shin, .Yod, .He],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 25 ∧ verseTotal .Hebrew v1_351 = 1457 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:21 (Pym 32, 1836). -/
def v1_352 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Vav, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Qof, .Yod, .Shin]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 32 ∧ verseTotal .Hebrew v1_352 = 1836 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:22 (Pym 46, 2388). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Alef, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Qof, .Yod, .Shin],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 46 ∧ verseTotal .Hebrew v1_353 = 2388 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:23 (Pym 25, 2083). -/
def v1_354 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Ayin, .Dalet, .Resh],
    [.Vav, .Yod, .Resh, .Mem, .Vav, .Tav],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 25 ∧ verseTotal .Hebrew v1_354 = 2083 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:24 (Pym 89, 6546). -/
def v1_355 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Pe, .Qof, .Vav, .Dalet, .Yod, .He, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Vav, .Tav],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 89 ∧ verseTotal .Hebrew v1_355 = 6546 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:25 (Pym 49, 2351). -/
def v1_356 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 49 ∧ verseTotal .Hebrew v1_356 = 2351 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:26 (Pym 37, 2808). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav, .Vav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 37 ∧ verseTotal .Hebrew v1_357 = 2808 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:27 (Pym 48, 2372). -/
def v1_358 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Alef, .Het, .Resh, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Mem, .Bet, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 48 ∧ verseTotal .Hebrew v1_358 = 2372 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:28 (Pym 77, 5810). -/
def v1_359 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Mem, .Dalet, .MemFinal],
    [.Lamed, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Het, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Tet, .He, .Resh, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 77 ∧ verseTotal .Hebrew v1_359 = 5810 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:29 (Pym 59, 4381). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Lamed, .Het, .MemFinal],
    [.He, .Mem, .Ayin, .Resh, .Kaf, .Tav],
    [.Vav, .Lamed, .Samekh, .Lamed, .Tav],
    [.Lamed, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Resh, .Qof, .Yod, .Qof, .Yod],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .Het, .Bet, .Tav],
    [.Vav, .Lamed, .Mem, .Resh, .Bet, .Kaf, .Tav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Mem, .Shin, .Vav, .Resh, .He],
    [.Vav, .Mem, .Dalet, .He]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 59 ∧ verseTotal .Hebrew v1_360 = 4381 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:30 (Pym 35, 1738). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Ayin, .Mem, .Dalet],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .He, .Dalet, .Vav, .Tav],
    [.Vav, .Lamed, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Ayin, .Resh, .Bet]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 35 ∧ verseTotal .Hebrew v1_361 = 1738 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:31 (Pym 64, 4525). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Bet, .Tav, .Vav, .Tav],
    [.Lamed, .Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 64 ∧ verseTotal .Hebrew v1_362 = 4525 := ⟨rfl, rfl⟩

/-- 1 Chronicles 23:32 (Pym 61, 6197). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Tav],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 61 ∧ verseTotal .Hebrew v1_363 = 6197 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:1 (Pym 44, 2348). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Mem, .Het, .Lamed, .Qof, .Vav, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 44 ∧ verseTotal .Hebrew v1_364 = 2348 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:2 (Pym 53, 2068). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Kaf, .He, .Nun, .Vav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 53 ∧ verseTotal .Hebrew v1_365 = 2068 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:3 (Pym 54, 2974). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof, .MemFinal],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Lamed, .Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .Tav, .MemFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 54 ∧ verseTotal .Hebrew v1_366 = 2974 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:4 (Pym 98, 7597). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Shin, .Yod],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Vav, .Yod, .Het, .Lamed, .Qof, .Vav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .Mem, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .He]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 98 ∧ verseTotal .Hebrew v1_367 = 7597 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:5 (Pym 62, 3732). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Qof, .Vav, .MemFinal],
    [.Bet, .Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Shin, .Resh, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Bet, .Bet, .Nun, .Yod],
    [.Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 62 ∧ verseTotal .Hebrew v1_368 = 3732 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:6 (Pym 118, 6579). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Alef, .Lamed],
    [.He, .Samekh, .Vav, .Pe, .Resh],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Yod, .Tav, .Resh],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet],
    [.Alef, .Het, .Dalet],
    [.Alef, .Het, .Zayin],
    [.Lamed, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Het, .Zayin],
    [.Alef, .Het, .Zayin],
    [.Lamed, .Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 118 ∧ verseTotal .Hebrew v1_369 = 6579 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:7 (Pym 33, 1680). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Resh, .Yod, .Bet],
    [.Lamed, .Yod, .Dalet, .Ayin, .Yod, .He],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 33 ∧ verseTotal .Hebrew v1_370 = 1680 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:8 (Pym 21, 1870). -/
def v1_371 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Resh, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .Ayin, .Yod]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 21 ∧ verseTotal .Hebrew v1_371 = 1870 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:9 (Pym 21, 1293). -/
def v1_372 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod, .He],
    [.He, .Het, .Mem, .Yod, .Shin, .Yod],
    [.Lamed, .Mem, .Yod, .Mem, .NunFinal],
    [.He, .Shin, .Shin, .Yod]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 21 ∧ verseTotal .Hebrew v1_372 = 1293 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:10 (Pym 21, 1081). -/
def v1_373 : VerseOf .Hebrew := [
    [.Lamed, .He, .Qof, .Vav, .TsadiFinal],
    [.He, .Shin, .Bet, .Ayin, .Yod],
    [.Lamed, .Alef, .Bet, .Yod, .He],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 21 ∧ verseTotal .Hebrew v1_373 = 1081 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:11 (Pym 22, 2207). -/
def v1_374 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin, .Vav, .Ayin],
    [.He, .Tav, .Shin, .Ayin, .Yod],
    [.Lamed, .Shin, .Kaf, .Nun, .Yod, .He, .Vav],
    [.He, .Ayin, .Shin, .Resh, .Yod]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 22 ∧ verseTotal .Hebrew v1_374 = 2207 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:12 (Pym 26, 2893). -/
def v1_375 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Lamed, .Yod, .Shin, .Yod, .Bet],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Yod, .Qof, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 26 ∧ verseTotal .Hebrew v1_375 = 2893 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:13 (Pym 25, 2521). -/
def v1_376 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Pe, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Yod, .Shin, .Bet, .Alef, .Bet],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 25 ∧ verseTotal .Hebrew v1_376 = 2521 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:14 (Pym 22, 2439). -/
def v1_377 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Lamed, .Gimel, .He],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 22 ∧ verseTotal .Hebrew v1_377 = 2439 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:15 (Pym 25, 2468). -/
def v1_378 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Zayin, .Yod, .Resh],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .He, .Pe, .Tsadi, .TsadiFinal],
    [.Shin, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 25 ∧ verseTotal .Hebrew v1_378 = 2468 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:16 (Pym 26, 2689). -/
def v1_379 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Tav, .Het, .Yod, .He],
    [.Tav, .Shin, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Yod, .Het, .Zayin, .Qof, .Alef, .Lamed],
    [.He, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 26 ∧ verseTotal .Hebrew v1_379 = 2689 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:17 (Pym 29, 1894). -/
def v1_380 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Kaf, .Yod, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Mem, .Vav, .Lamed],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 29 ∧ verseTotal .Hebrew v1_380 = 1894 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:18 (Pym 34, 2418). -/
def v1_381 : VerseOf .Hebrew := [
    [.Lamed, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Zayin, .Yod, .He, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 34 ∧ verseTotal .Hebrew v1_381 = 2418 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:19 (Pym 65, 3773). -/
def v1_382 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 65 ∧ verseTotal .Hebrew v1_382 = 3773 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:20 (Pym 43, 2110). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Shin, .Vav, .Bet, .Alef, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Vav, .Bet, .Alef, .Lamed],
    [.Yod, .Het, .Dalet, .Yod, .He, .Vav]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 43 ∧ verseTotal .Hebrew v1_383 = 2110 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:21 (Pym 25, 1415). -/
def v1_384 : VerseOf .Hebrew := [
    [.Lamed, .Resh, .Het, .Bet, .Yod, .He, .Vav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Resh, .Het, .Bet, .Yod, .He, .Vav],
    [.He, .Resh, .Alef, .Shin],
    [.Yod, .Shin, .Yod, .He]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 25 ∧ verseTotal .Hebrew v1_384 = 1415 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:22 (Pym 23, 2407). -/
def v1_385 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Tsadi, .He, .Resh, .Yod],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Yod, .Het, .Tav]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 23 ∧ verseTotal .Hebrew v1_385 = 2407 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:23 (Pym 42, 2204). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Resh, .Yod, .He, .Vav],
    [.Alef, .Mem, .Resh, .Yod, .He, .Vav],
    [.He, .Shin, .Nun, .Yod],
    [.Yod, .Het, .Zayin, .Yod, .Alef, .Lamed],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Qof, .Mem, .Ayin, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 42 ∧ verseTotal .Hebrew v1_386 = 2204 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:24 (Pym 24, 968). -/
def v1_387 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Mem, .Yod, .Kaf, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Yod, .Kaf, .He],
    [.Shin, .Mem, .Vav, .Resh]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 24 ∧ verseTotal .Hebrew v1_387 = 968 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:25 (Pym 25, 1084). -/
def v1_388 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod],
    [.Mem, .Yod, .Kaf, .He],
    [.Yod, .Shin, .Yod, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Yod, .He],
    [.Zayin, .Kaf, .Resh, .Yod, .He, .Vav]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 25 ∧ verseTotal .Hebrew v1_388 = 1084 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:26 (Pym 28, 1190). -/
def v1_389 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Vav, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 28 ∧ verseTotal .Hebrew v1_389 = 1190 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:27 (Pym 31, 1586). -/
def v1_390 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Lamed, .Yod, .Ayin, .Zayin, .Yod, .He, .Vav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Shin, .He, .MemFinal],
    [.Vav, .Zayin, .Kaf, .Vav, .Resh],
    [.Vav, .Ayin, .Bet, .Resh, .Yod]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 31 ∧ verseTotal .Hebrew v1_390 = 1586 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:28 (Pym 22, 621). -/
def v1_391 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Het, .Lamed, .Yod],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 22 ∧ verseTotal .Hebrew v1_391 = 621 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:29 (Pym 16, 1201). -/
def v1_392 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Yod, .Shin],
    [.Bet, .Nun, .Yod],
    [.Qof, .Yod, .Shin],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 16 ∧ verseTotal .Hebrew v1_392 = 1201 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:30 (Pym 44, 2553). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Ayin, .Dalet, .Resh],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 44 ∧ verseTotal .Hebrew v1_393 = 2553 := ⟨rfl, rfl⟩

/-- 1 Chronicles 24:31 (Pym 98, 5259). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Yod, .Lamed, .Vav],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Gimel, .Vav, .Resh, .Lamed, .Vav, .Tav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tsadi, .Dalet, .Vav, .Qof],
    [.Vav, .Alef, .Het, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.He, .Alef, .Bet, .Vav, .Tav],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Resh, .Alef, .Shin],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Qof, .Tet, .NunFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 98 ∧ verseTotal .Hebrew v1_394 = 5259 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:1 (Pym 92, 4629). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Dalet, .Lamed],
    [.Dalet, .Vav, .Yod, .Dalet],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Lamed, .Ayin, .Bet, .Dalet, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Vav, .He, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.Bet, .Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Bet, .Nun, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Tsadi, .Lamed, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Samekh, .Pe, .Resh, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Tav, .MemFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 92 ∧ verseTotal .Hebrew v1_395 = 4629 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:2 (Pym 55, 2427). -/
def v1_396 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Alef, .Shin, .Resh, .Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Alef, .Samekh, .PeFinal],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 55 ∧ verseTotal .Hebrew v1_396 = 2427 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:3 (Pym 89, 5254). -/
def v1_397 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Tsadi, .Resh, .Yod],
    [.Vav, .Yod, .Shin, .Ayin, .Yod, .He, .Vav],
    [.Het, .Shin, .Bet, .Yod, .He, .Vav],
    [.Vav, .Mem, .Tav, .Tav, .Yod, .He, .Vav],
    [.Shin, .Shin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Yod, .Dalet, .Vav, .Tav, .Vav, .NunFinal],
    [.Bet, .Kaf, .Nun, .Vav, .Resh],
    [.He, .Nun, .Bet, .Alef],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Lamed, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 89 ∧ verseTotal .Hebrew v1_397 = 5254 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:4 (Pym 92, 6469). -/
def v1_398 : VerseOf .Hebrew := [
    [.Lamed, .He, .Yod, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Yod, .Mem, .NunFinal],
    [.Bet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Tav, .Nun, .Yod, .He, .Vav],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Shin, .Bet, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Yod, .Mem, .Vav, .Tav],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Het, .Nun, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Alef, .Tav, .He],
    [.Gimel, .Dalet, .Lamed, .Tav, .Yod],
    [.Vav, .Resh, .Mem, .Mem, .Tav, .Yod],
    [.Ayin, .Zayin, .Resh],
    [.Yod, .Shin, .Bet, .Qof, .Shin, .He],
    [.Mem, .Lamed, .Vav, .Tav, .Yod],
    [.He, .Vav, .Tav, .Yod, .Resh],
    [.Mem, .Het, .Zayin, .Yod, .Alef, .Vav, .Tav]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 92 ∧ verseTotal .Hebrew v1_398 = 6469 := ⟨rfl, rfl⟩

/-- 1 Chronicles 25:5 (Pym 76, 4124). -/
def v1_399 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Mem, .NunFinal],
    [.Het, .Zayin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .NunFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Mem, .NunFinal],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Shin, .Lamed, .Vav, .Shin]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 76 ∧ verseTotal .Hebrew v1_399 = 4124 := ⟨rfl, rfl⟩
