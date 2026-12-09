/-!
# The Tapestry — Tanakh 01-Gen, part 4 of 4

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


/-- Genesis 41:5 (Pym 48, 3768). -/
def v3_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Shin, .NunFinal],
    [.Vav, .Yod, .Het, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Bet, .Resh, .Yod, .Alef, .Vav, .Tav],
    [.Vav, .Tet, .Bet, .Vav, .Tav]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 48 ∧ verseTotal .Hebrew v3_0 = 3768 := ⟨rfl, rfl⟩

/-- Genesis 41:6 (Pym 37, 3098). -/
def v3_1 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Dalet, .Qof, .Vav, .Tav],
    [.Vav, .Shin, .Dalet, .Vav, .Pe, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Het, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 37 ∧ verseTotal .Hebrew v3_1 = 3098 := ⟨rfl, rfl⟩

/-- Genesis 41:7 (Pym 60, 4458). -/
def v3_2 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Lamed, .Ayin, .Nun, .He],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Dalet, .Qof, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Bet, .Resh, .Yod, .Alef, .Vav, .Tav],
    [.Vav, .He, .Mem, .Lamed, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Yod, .Qof, .TsadiFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Het, .Lamed, .Vav, .MemFinal]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 60 ∧ verseTotal .Hebrew v3_2 = 4458 := ⟨rfl, rfl⟩

/-- Genesis 41:8 (Pym 86, 6316). -/
def v3_3 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Tav, .Pe, .Ayin, .MemFinal],
    [.Resh, .Vav, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Tet, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Yod, .He],
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Het, .Lamed, .Mem, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Pe, .Vav, .Tav, .Resh],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 86 ∧ verseTotal .Hebrew v3_3 = 6316 := ⟨rfl, rfl⟩

/-- Genesis 41:9 (Pym 41, 3072). -/
def v3_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Shin, .Resh],
    [.He, .Mem, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Het, .Tet, .Alef, .Yod],
    [.Alef, .Nun, .Yod],
    [.Mem, .Zayin, .Kaf, .Yod, .Resh],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 41 ∧ verseTotal .Hebrew v3_4 = 3072 := ⟨rfl, rfl⟩

/-- Genesis 41:10 (Pym 50, 4716). -/
def v3_5 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Ayin, .He],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .Mem, .Shin, .Mem, .Resh],
    [.Bet, .Yod, .Tav],
    [.Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh],
    [.He, .Alef, .Pe, .Yod, .MemFinal]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 50 ∧ verseTotal .Hebrew v3_5 = 4716 := ⟨rfl, rfl⟩

/-- Genesis 41:11 (Pym 43, 1677). -/
def v3_6 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Lamed, .Mem, .He],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Het, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Tav, .Resh, .Vav, .NunFinal],
    [.Het, .Lamed, .Mem, .Vav],
    [.Het, .Lamed, .Mem, .Nun, .Vav]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 43 ∧ verseTotal .Hebrew v3_6 = 1677 := ⟨rfl, rfl⟩

/-- Genesis 41:12 (Pym 61, 5339). -/
def v3_7 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Nun, .Ayin, .Resh],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Shin, .Resh],
    [.He, .Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Nun, .Samekh, .Pe, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Pe, .Tav, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Mem, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Het, .Lamed, .Mem, .Vav],
    [.Pe, .Tav, .Resh]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 61 ∧ verseTotal .Hebrew v3_7 = 5339 := ⟨rfl, rfl⟩

/-- Genesis 41:13 (Pym 38, 3164). -/
def v3_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Pe, .Tav, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Yod, .He],
    [.Alef, .Tav, .Yod],
    [.He, .Shin, .Yod, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Yod],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Lamed, .He]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 38 ∧ verseTotal .Hebrew v3_8 = 3164 := ⟨rfl, rfl⟩

/-- Genesis 41:14 (Pym 59, 3595). -/
def v3_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Resh, .Yod, .Tsadi, .He, .Vav],
    [.Mem, .NunFinal],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Gimel, .Lamed, .Het],
    [.Vav, .Yod, .Het, .Lamed, .PeFinal],
    [.Shin, .Mem, .Lamed, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 59 ∧ verseTotal .Hebrew v3_9 = 3595 := ⟨rfl, rfl⟩

/-- Genesis 41:15 (Pym 66, 5824). -/
def v3_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Het, .Lamed, .Mem, .Tav, .Yod],
    [.Vav, .Pe, .Tav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Pe, .Tav, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 66 ∧ verseTotal .Hebrew v3_10 = 5824 := ⟨rfl, rfl⟩

/-- Genesis 41:16 (Pym 42, 2788). -/
def v3_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 42 ∧ verseTotal .Hebrew v3_11 = 2788 := ⟨rfl, rfl⟩

/-- Genesis 41:17 (Pym 36, 2179). -/
def v3_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Het, .Lamed, .Mem, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 36 ∧ verseTotal .Hebrew v3_12 = 2179 := ⟨rfl, rfl⟩

/-- Genesis 41:18 (Pym 47, 4906). -/
def v3_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Ayin, .Lamed, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Resh, .Vav, .Tav],
    [.Bet, .Resh, .Yod, .Alef, .Vav, .Tav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Yod, .Pe, .Tav],
    [.Tav, .Alef, .Resh],
    [.Vav, .Tav, .Resh, .Ayin, .Yod, .Nun, .He],
    [.Bet, .Alef, .Het, .Vav]
  ]
theorem v3_13_pair : verseCount .Hebrew v3_13 = 47 ∧ verseTotal .Hebrew v3_13 = 4906 := ⟨rfl, rfl⟩

/-- Genesis 41:19 (Pym 74, 7256). -/
def v3_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Resh, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Vav, .Tav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal],
    [.Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Resh, .Ayin, .Vav, .Tav],
    [.Tav, .Alef, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Resh, .Qof, .Vav, .Tav],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Kaf, .He, .Nun, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Ayin]
  ]
theorem v3_14_pair : verseCount .Hebrew v3_14 = 74 ∧ verseTotal .Hebrew v3_14 = 7256 := ⟨rfl, rfl⟩

/-- Genesis 41:20 (Pym 46, 5645). -/
def v3_15 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Kaf, .Lamed, .Nun, .He],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.He, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .He, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.He, .Resh, .Alef, .Shin, .Nun, .Vav, .Tav],
    [.He, .Bet, .Resh, .Yod, .Alef, .Tav]
  ]
theorem v3_15_pair : verseCount .Hebrew v3_15 = 46 ∧ verseTotal .Hebrew v3_15 = 5645 := ⟨rfl, rfl⟩

/-- Genesis 41:21 (Pym 55, 3201). -/
def v3_16 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef, .Nun, .He],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Bet, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Qof, .Resh, .Bet, .Nun, .He],
    [.Vav, .Mem, .Resh, .Alef, .Yod, .He, .NunFinal],
    [.Resh, .Ayin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Vav, .Alef, .Yod, .Qof, .TsadiFinal]
  ]
theorem v3_16_pair : verseCount .Hebrew v3_16 = 55 ∧ verseTotal .Hebrew v3_16 = 3201 := ⟨rfl, rfl⟩

/-- Genesis 41:22 (Pym 40, 2682). -/
def v3_17 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Bet, .Het, .Lamed, .Mem, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Tav],
    [.Bet, .Qof, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Vav, .Tet, .Bet, .Vav, .Tav]
  ]
theorem v3_17_pair : verseCount .Hebrew v3_17 = 40 ∧ verseTotal .Hebrew v3_17 = 2682 := ⟨rfl, rfl⟩

/-- Genesis 41:23 (Pym 41, 3668). -/
def v3_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.Tsadi, .Nun, .Mem, .Vav, .Tav],
    [.Dalet, .Qof, .Vav, .Tav],
    [.Shin, .Dalet, .Pe, .Vav, .Tav],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Tsadi, .Mem, .Het, .Vav, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v3_18_pair : verseCount .Hebrew v3_18 = 41 ∧ verseTotal .Hebrew v3_18 = 3668 := ⟨rfl, rfl⟩

/-- Genesis 41:24 (Pym 55, 3790). -/
def v3_19 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Lamed, .Ayin, .NunFinal],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Dalet, .Qof, .Tav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Gimel, .Yod, .Dalet],
    [.Lamed, .Yod]
  ]
theorem v3_19_pair : verseCount .Hebrew v3_19 = 55 ∧ verseTotal .Hebrew v3_19 = 3790 := ⟨rfl, rfl⟩

/-- Genesis 41:25 (Pym 52, 3038). -/
def v3_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Het, .Dalet],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_20_pair : verseCount .Hebrew v3_20 = 52 ∧ verseTotal .Hebrew v3_20 = 3038 := ⟨rfl, rfl⟩

/-- Genesis 41:26 (Pym 54, 4422). -/
def v3_21 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin],
    [.Pe, .Resh, .Tav],
    [.He, .Tet, .Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Het, .Lamed, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.He, .Vav, .Alef]
  ]
theorem v3_21_pair : verseCount .Hebrew v3_21 = 54 ∧ verseTotal .Hebrew v3_21 = 4422 := ⟨rfl, rfl⟩

/-- Genesis 41:27 (Pym 77, 7532). -/
def v3_22 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin],
    [.He, .Pe, .Resh, .Vav, .Tav],
    [.He, .Resh, .Qof, .Vav, .Tav],
    [.Vav, .He, .Resh, .Ayin, .Tav],
    [.He, .Ayin, .Lamed, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Lamed, .Yod, .MemFinal],
    [.He, .Resh, .Qof, .Vav, .Tav],
    [.Shin, .Dalet, .Pe, .Vav, .Tav],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.Resh, .Ayin, .Bet]
  ]
theorem v3_22_pair : verseCount .Hebrew v3_22 = 77 ∧ verseTotal .Hebrew v3_22 = 7532 := ⟨rfl, rfl⟩

/-- Genesis 41:28 (Pym 43, 3660). -/
def v3_23 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_23_pair : verseCount .Hebrew v3_23 = 43 ∧ verseTotal .Hebrew v3_23 = 3660 := ⟨rfl, rfl⟩

/-- Genesis 41:29 (Pym 32, 2379). -/
def v3_24 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_24_pair : verseCount .Hebrew v3_24 = 32 ∧ verseTotal .Hebrew v3_24 = 2379 := ⟨rfl, rfl⟩

/-- Genesis 41:30 (Pym 53, 3949). -/
def v3_25 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Mem, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Alef, .Het, .Resh, .Yod, .He, .NunFinal],
    [.Vav, .Nun, .Shin, .Kaf, .Het],
    [.Kaf, .Lamed],
    [.He, .Shin, .Bet, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed, .He],
    [.He, .Resh, .Ayin, .Bet],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_25_pair : verseCount .Hebrew v3_25 = 53 ∧ verseTotal .Hebrew v3_25 = 3949 := ⟨rfl, rfl⟩

/-- Genesis 41:31 (Pym 44, 1673). -/
def v3_26 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.He, .Shin, .Bet, .Ayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.He, .Vav, .Alef],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_26_pair : verseCount .Hebrew v3_26 = 44 ∧ verseTotal .Hebrew v3_26 = 1673 := ⟨rfl, rfl⟩

/-- Genesis 41:32 (Pym 59, 3378). -/
def v3_27 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Nun, .Vav, .Tav],
    [.He, .Het, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Mem, .Ayin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav]
  ]
theorem v3_27_pair : verseCount .Hebrew v3_27 = 59 ∧ verseTotal .Hebrew v3_27 = 3378 := ⟨rfl, rfl⟩

/-- Genesis 41:33 (Pym 39, 3048). -/
def v3_28 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Yod, .Shin],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Tav, .He, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_28_pair : verseCount .Hebrew v3_28 = 39 ∧ verseTotal .Hebrew v3_28 = 3048 := ⟨rfl, rfl⟩

/-- Genesis 41:34 (Pym 49, 4107). -/
def v3_29 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Shin, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Pe, .Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Bet, .Ayin]
  ]
theorem v3_29_pair : verseCount .Hebrew v3_29 = 49 ∧ verseTotal .Hebrew v3_29 = 4107 := ⟨rfl, rfl⟩

/-- Genesis 41:35 (Pym 60, 4604). -/
def v3_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Tet, .Bet, .Tav],
    [.He, .Bet, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Tsadi, .Bet, .Resh, .Vav],
    [.Bet, .Resh],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav]
  ]
theorem v3_30_pair : verseCount .Hebrew v3_30 = 60 ∧ verseTotal .Hebrew v3_30 = 4604 := ⟨rfl, rfl⟩

/-- Genesis 41:36 (Pym 61, 4988). -/
def v3_31 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Kaf, .Lamed],
    [.Lamed, .Pe, .Qof, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.Alef, .Shin, .Resh],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Resh, .Ayin, .Bet]
  ]
theorem v3_31_pair : verseCount .Hebrew v3_31 = 61 ∧ verseTotal .Hebrew v3_31 = 4988 := ⟨rfl, rfl⟩

/-- Genesis 41:37 (Pym 31, 1035). -/
def v3_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v3_32_pair : verseCount .Hebrew v3_32 = 31 ∧ verseTotal .Hebrew v3_32 = 1035 := ⟨rfl, rfl⟩

/-- Genesis 41:38 (Pym 40, 2073). -/
def v3_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Kaf, .Zayin, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Resh, .Vav, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v3_33_pair : verseCount .Hebrew v3_33 = 40 ∧ verseTotal .Hebrew v3_33 = 2073 := ⟨rfl, rfl⟩

/-- Genesis 41:39 (Pym 55, 2814). -/
def v3_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Vav, .Dalet, .Yod, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Bet, .Vav, .NunFinal],
    [.Vav, .Het, .Kaf, .MemFinal],
    [.Kaf, .Mem, .Vav, .KafFinal]
  ]
theorem v3_34_pair : verseCount .Hebrew v3_34 = 55 ∧ verseTotal .Hebrew v3_34 = 2814 := ⟨rfl, rfl⟩

/-- Genesis 41:40 (Pym 40, 2668). -/
def v3_35 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod, .KafFinal],
    [.Yod, .Shin, .Qof],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Resh, .Qof],
    [.He, .Kaf, .Samekh, .Alef],
    [.Alef, .Gimel, .Dalet, .Lamed],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v3_35_pair : verseCount .Hebrew v3_35 = 40 ∧ verseTotal .Hebrew v3_35 = 2668 := ⟨rfl, rfl⟩

/-- Genesis 41:41 (Pym 37, 3107). -/
def v3_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_36_pair : verseCount .Hebrew v3_36 = 37 ∧ verseTotal .Hebrew v3_36 = 3107 := ⟨rfl, rfl⟩

/-- Genesis 41:42 (Pym 68, 5179). -/
def v3_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Tet, .Bet, .Ayin, .Tav, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Alef, .Tav, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Shin, .Shin],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Resh, .Bet, .Dalet],
    [.He, .Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Vav]
  ]
theorem v3_37_pair : verseCount .Hebrew v3_37 = 68 ∧ verseTotal .Hebrew v3_37 = 5179 := ⟨rfl, rfl⟩

/-- Genesis 41:43 (Pym 59, 4708). -/
def v3_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Bet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Resh, .Kaf, .Bet, .Tav],
    [.He, .Mem, .Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Bet, .Resh, .KafFinal],
    [.Vav, .Nun, .Tav, .Vav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_38_pair : verseCount .Hebrew v3_38 = 59 ∧ verseTotal .Hebrew v3_38 = 4708 := ⟨rfl, rfl⟩

/-- Genesis 41:44 (Pym 61, 3749). -/
def v3_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Lamed, .Ayin, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_39_pair : verseCount .Hebrew v3_39 = 61 ∧ verseTotal .Hebrew v3_39 = 3749 := ⟨rfl, rfl⟩

/-- Genesis 41:45 (Pym 71, 5763). -/
def v3_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Shin, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Tsadi, .Pe, .Nun, .Tav],
    [.Pe, .Ayin, .Nun, .Het],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .Samekh, .Nun, .Tav],
    [.Bet, .Tav],
    [.Pe, .Vav, .Tet, .Yod],
    [.Pe, .Resh, .Ayin],
    [.Kaf, .He, .NunFinal],
    [.Alef, .NunFinal],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_40_pair : verseCount .Hebrew v3_40 = 71 ∧ verseTotal .Hebrew v3_40 = 5763 := ⟨rfl, rfl⟩

/-- Genesis 41:46 (Pym 69, 4205). -/
def v3_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_41_pair : verseCount .Hebrew v3_41 = 69 ∧ verseTotal .Hebrew v3_41 = 4205 := ⟨rfl, rfl⟩

/-- Genesis 41:47 (Pym 25, 2493). -/
def v3_42 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Bet, .Ayin],
    [.Lamed, .Qof, .Mem, .Tsadi, .Yod, .MemFinal]
  ]
theorem v3_42_pair : verseCount .Hebrew v3_42 = 25 ∧ verseTotal .Hebrew v3_42 = 2493 := ⟨rfl, rfl⟩

/-- Genesis 41:48 (Pym 74, 6084). -/
def v3_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Kaf, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Shin, .Dalet, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod, .He],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Tav, .Vav, .Kaf, .He]
  ]
theorem v3_43_pair : verseCount .Hebrew v3_43 = 74 ∧ verseTotal .Hebrew v3_43 = 6084 := ⟨rfl, rfl⟩

/-- Genesis 41:49 (Pym 45, 2029). -/
def v3_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Resh],
    [.Kaf, .Het, .Vav, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Het, .Dalet, .Lamed],
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v3_44_pair : verseCount .Hebrew v3_44 = 45 ∧ verseTotal .Hebrew v3_44 = 2029 := ⟨rfl, rfl⟩

/-- Genesis 41:50 (Pym 59, 4471). -/
def v3_45 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Lamed, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Shin, .Nun, .Tav],
    [.He, .Resh, .Ayin, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Alef, .Samekh, .Nun, .Tav],
    [.Bet, .Tav],
    [.Pe, .Vav, .Tet, .Yod],
    [.Pe, .Resh, .Ayin],
    [.Kaf, .He, .NunFinal],
    [.Alef, .Vav, .NunFinal]
  ]
theorem v3_45_pair : verseCount .Hebrew v3_45 = 59 ∧ verseTotal .Hebrew v3_45 = 4471 := ⟨rfl, rfl⟩

/-- Genesis 41:51 (Pym 52, 3851). -/
def v3_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Mem, .Nun, .Shin, .He],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v3_46_pair : verseCount .Hebrew v3_46 = 52 ∧ verseTotal .Hebrew v3_46 = 3851 := ⟨rfl, rfl⟩

/-- Genesis 41:52 (Pym 37, 2638). -/
def v3_47 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Pe, .Resh, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Nun, .Yod, .Yod]
  ]
theorem v3_47_pair : verseCount .Hebrew v3_47 = 37 ∧ verseTotal .Hebrew v3_47 = 2638 := ⟨rfl, rfl⟩

/-- Genesis 41:53 (Pym 32, 2824). -/
def v3_48 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed, .Yod, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.He, .Shin, .Bet, .Ayin],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_48_pair : verseCount .Hebrew v3_48 = 32 ∧ verseTotal .Hebrew v3_48 = 2824 := ⟨rfl, rfl⟩

/-- Genesis 41:54 (Pym 66, 4359). -/
def v3_49 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Lamed, .Yod, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .He],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v3_49_pair : verseCount .Hebrew v3_49 = 66 ∧ verseTotal .Hebrew v3_49 = 4359 := ⟨rfl, rfl⟩

/-- Genesis 41:55 (Pym 73, 5217). -/
def v3_50 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Ayin, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v3_50_pair : verseCount .Hebrew v3_50 = 73 ∧ verseTotal .Hebrew v3_50 = 5217 := ⟨rfl, rfl⟩

/-- Genesis 41:56 (Pym 67, 4557). -/
def v3_51 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Resh],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_51_pair : verseCount .Hebrew v3_51 = 67 ∧ verseTotal .Hebrew v3_51 = 4557 := ⟨rfl, rfl⟩

/-- Genesis 41:57 (Pym 42, 2235). -/
def v3_52 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_52_pair : verseCount .Hebrew v3_52 = 42 ∧ verseTotal .Hebrew v3_52 = 2235 := ⟨rfl, rfl⟩

/-- Genesis 42:1 (Pym 43, 3242). -/
def v3_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Shin, .Bet, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.Tav, .Tav, .Resh, .Alef, .Vav]
  ]
theorem v3_53_pair : verseCount .Hebrew v3_53 = 43 ∧ verseTotal .Hebrew v3_53 = 3242 := ⟨rfl, rfl⟩

/-- Genesis 42:2 (Pym 55, 4508). -/
def v3_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Shin, .Bet, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Resh, .Dalet, .Vav],
    [.Shin, .Mem, .He],
    [.Vav, .Shin, .Bet, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Vav, .Tav]
  ]
theorem v3_54_pair : verseCount .Hebrew v3_54 = 55 ∧ verseTotal .Hebrew v3_54 = 4508 := ⟨rfl, rfl⟩

/-- Genesis 42:3 (Pym 28, 2130). -/
def v3_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Bet, .Resh],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_55_pair : verseCount .Hebrew v3_55 = 28 ∧ verseTotal .Hebrew v3_55 = 2130 := ⟨rfl, rfl⟩

/-- Genesis 42:4 (Pym 48, 2606). -/
def v3_56 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Qof, .Resh, .Alef, .Nun, .Vav],
    [.Alef, .Samekh, .Vav, .NunFinal]
  ]
theorem v3_56_pair : verseCount .Hebrew v3_56 = 48 ∧ verseTotal .Hebrew v3_56 = 2606 := ⟨rfl, rfl⟩

/-- Genesis 42:5 (Pym 43, 2456). -/
def v3_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_57_pair : verseCount .Hebrew v3_57 = 43 ∧ verseTotal .Hebrew v3_57 = 2456 := ⟨rfl, rfl⟩

/-- Genesis 42:6 (Pym 66, 3378). -/
def v3_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Vav, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Tet],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Vav, .Alef],
    [.He, .Mem, .Shin, .Bet, .Yod, .Resh],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v3_58_pair : verseCount .Hebrew v3_58 = 66 ∧ verseTotal .Hebrew v3_58 = 3378 := ⟨rfl, rfl⟩

/-- Genesis 42:7 (Pym 80, 5560). -/
def v3_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .Kaf, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Shin, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_59_pair : verseCount .Hebrew v3_59 = 80 ∧ verseTotal .Hebrew v3_59 = 5560 := ⟨rfl, rfl⟩

/-- Genesis 42:8 (Pym 24, 1136). -/
def v3_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Kaf, .Resh, .He, .Vav]
  ]
theorem v3_60_pair : verseCount .Hebrew v3_60 = 24 ∧ verseTotal .Hebrew v3_60 = 1136 := ⟨rfl, rfl⟩

/-- Genesis 42:9 (Pym 63, 5493). -/
def v3_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Tav, .MemFinal]
  ]
theorem v3_61_pair : verseCount .Hebrew v3_61 = 63 ∧ verseTotal .Hebrew v3_61 = 5493 := ⟨rfl, rfl⟩

/-- Genesis 42:10 (Pym 32, 1110). -/
def v3_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_62_pair : verseCount .Hebrew v3_62 = 32 ∧ verseTotal .Hebrew v3_62 = 1110 := ⟨rfl, rfl⟩

/-- Genesis 42:11 (Pym 42, 1322). -/
def v3_63 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Nun, .Het, .Nun, .Vav],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v3_63_pair : verseCount .Hebrew v3_63 = 42 ∧ verseTotal .Hebrew v3_63 = 1322 := ⟨rfl, rfl⟩

/-- Genesis 42:12 (Pym 30, 2446). -/
def v3_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav]
  ]
theorem v3_64_pair : verseCount .Hebrew v3_64 = 30 ∧ verseTotal .Hebrew v3_64 = 2446 := ⟨rfl, rfl⟩

/-- Genesis 42:13 (Pym 73, 3284). -/
def v3_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .He, .Alef, .Het, .Dalet],
    [.Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v3_65_pair : verseCount .Hebrew v3_65 = 73 ∧ verseTotal .Hebrew v3_65 = 3284 := ⟨rfl, rfl⟩

/-- Genesis 42:14 (Pym 41, 2744). -/
def v3_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v3_66_pair : verseCount .Hebrew v3_66 = 41 ∧ verseTotal .Hebrew v3_66 = 2744 := ⟨rfl, rfl⟩

/-- Genesis 42:15 (Pym 44, 2224). -/
def v3_67 : VerseOf .Hebrew := [
    [.Bet, .Zayin, .Alef, .Tav],
    [.Tav, .Bet, .Het, .Nun, .Vav],
    [.Het, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .MemFinal],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Mem, .Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Bet, .Vav, .Alef],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.He, .Nun, .He]
  ]
theorem v3_67_pair : verseCount .Hebrew v3_67 = 44 ∧ verseTotal .Hebrew v3_67 = 2224 := ⟨rfl, rfl⟩

/-- Genesis 42:16 (Pym 72, 4290). -/
def v3_68 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Vav],
    [.Mem, .Kaf, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.He, .Alef, .Samekh, .Resh, .Vav],
    [.Vav, .Yod, .Bet, .Het, .Nun, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.He, .Alef, .Mem, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v3_68_pair : verseCount .Hebrew v3_68 = 72 ∧ verseTotal .Hebrew v3_68 = 4290 := ⟨rfl, rfl⟩

/-- Genesis 42:17 (Pym 22, 2339). -/
def v3_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Mem, .Resh],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_69_pair : verseCount .Hebrew v3_69 = 22 ∧ verseTotal .Hebrew v3_69 = 2339 := ⟨rfl, rfl⟩

/-- Genesis 42:18 (Pym 47, 2780). -/
def v3_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Het, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .Resh, .Alef]
  ]
theorem v3_70_pair : verseCount .Hebrew v3_70 = 47 ∧ verseTotal .Hebrew v3_70 = 2780 := ⟨rfl, rfl⟩

/-- Genesis 42:19 (Pym 56, 3848). -/
def v3_71 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .Alef, .Samekh, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Shin, .Mem, .Resh, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Shin, .Bet, .Resh],
    [.Resh, .Ayin, .Bet, .Vav, .NunFinal],
    [.Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_71_pair : verseCount .Hebrew v3_71 = 56 ∧ verseTotal .Hebrew v3_71 = 3848 := ⟨rfl, rfl⟩

/-- Genesis 42:20 (Pym 47, 2850). -/
def v3_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Tav, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Nun, .Vav],
    [.Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal]
  ]
theorem v3_72_pair : verseCount .Hebrew v3_72 = 47 ∧ verseTotal .Hebrew v3_72 = 2850 := ⟨rfl, rfl⟩

/-- Genesis 42:21 (Pym 90, 5347). -/
def v3_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Bet, .Lamed],
    [.Alef, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Tsadi, .Resh, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Bet, .He, .Tav, .Het, .Nun, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Tsadi, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v3_73_pair : verseCount .Hebrew v3_73 = 90 ∧ verseTotal .Hebrew v3_73 = 5347 := ⟨rfl, rfl⟩

/-- Genesis 42:22 (Pym 66, 4273). -/
def v3_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tet, .Alef, .Vav],
    [.Bet, .Yod, .Lamed, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .Mem, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Dalet, .Resh, .Shin]
  ]
theorem v3_74_pair : verseCount .Hebrew v3_74 = 66 ∧ verseTotal .Hebrew v3_74 = 4273 := ⟨rfl, rfl⟩

/-- Genesis 42:23 (Pym 30, 1475). -/
def v3_75 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Lamed, .Yod, .TsadiFinal],
    [.Bet, .Yod, .Nun, .Tav, .MemFinal]
  ]
theorem v3_75_pair : verseCount .Hebrew v3_75 = 30 ∧ verseTotal .Hebrew v3_75 = 1475 := ⟨rfl, rfl⟩

/-- Genesis 42:24 (Pym 61, 3374). -/
def v3_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Mem, .Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v3_76_pair : verseCount .Hebrew v3_76 = 61 ∧ verseTotal .Hebrew v3_76 = 3374 := ⟨rfl, rfl⟩

/-- Genesis 42:25 (Pym 66, 4180). -/
def v3_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Resh],
    [.Vav, .Lamed, .He, .Shin, .Yod, .Bet],
    [.Kaf, .Samekh, .Pe, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Shin, .Qof, .Vav],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Tsadi, .Dalet, .He],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .NunFinal]
  ]
theorem v3_77_pair : verseCount .Hebrew v3_77 = 66 ∧ verseTotal .Hebrew v3_77 = 4180 := ⟨rfl, rfl⟩

/-- Genesis 42:26 (Pym 27, 2121). -/
def v3_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .Bet, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Mem, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v3_78_pair : verseCount .Hebrew v3_78 = 27 ∧ verseTotal .Hebrew v3_78 = 2121 := ⟨rfl, rfl⟩

/-- Genesis 42:27 (Pym 58, 4567). -/
def v3_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Qof, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Mem, .Samekh, .Pe, .Vav, .Alef],
    [.Lamed, .Het, .Mem, .Resh, .Vav],
    [.Bet, .Mem, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Vav]
  ]
theorem v3_79_pair : verseCount .Hebrew v3_79 = 58 ∧ verseTotal .Hebrew v3_79 = 4567 := ⟨rfl, rfl⟩

/-- Genesis 42:28 (Pym 74, 3817). -/
def v3_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Vav, .Shin, .Bet],
    [.Kaf, .Samekh, .Pe, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Nun, .He],
    [.Bet, .Alef, .Mem, .Tav, .Het, .Tav, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Bet, .MemFinal],
    [.Vav, .Yod, .Het, .Resh, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav]
  ]
theorem v3_80_pair : verseCount .Hebrew v3_80 = 74 ∧ verseTotal .Hebrew v3_80 = 3817 := ⟨rfl, rfl⟩

/-- Genesis 42:29 (Pym 47, 2725). -/
def v3_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_81_pair : verseCount .Hebrew v3_81 = 47 ∧ verseTotal .Hebrew v3_81 = 2725 := ⟨rfl, rfl⟩

/-- Genesis 42:30 (Pym 44, 4109). -/
def v3_82 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Qof, .Shin, .Vav, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Kaf, .Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_82_pair : verseCount .Hebrew v3_82 = 44 ∧ verseTotal .Hebrew v3_82 = 4109 := ⟨rfl, rfl⟩

/-- Genesis 42:31 (Pym 31, 1014). -/
def v3_83 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .Yod, .Nun, .Vav],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v3_83_pair : verseCount .Hebrew v3_83 = 31 ∧ verseTotal .Hebrew v3_83 = 1014 := ⟨rfl, rfl⟩

/-- Genesis 42:32 (Pym 57, 2594). -/
def v3_84 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .He, .Qof, .Tet, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_84_pair : verseCount .Hebrew v3_84 = 57 ∧ verseTotal .Hebrew v3_84 = 2594 := ⟨rfl, rfl⟩

/-- Genesis 42:33 (Pym 75, 4077). -/
def v3_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Bet, .Vav, .NunFinal],
    [.Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Vav, .Lamed, .Kaf, .Vav]
  ]
theorem v3_85_pair : verseCount .Hebrew v3_85 = 75 ∧ verseTotal .Hebrew v3_85 = 4077 := ⟨rfl, rfl⟩

/-- Genesis 42:34 (Pym 72, 4615). -/
def v3_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Dalet, .Ayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Samekh, .Het, .Resh, .Vav]
  ]
theorem v3_86_pair : verseCount .Hebrew v3_86 = 72 ∧ verseTotal .Hebrew v3_86 = 4615 := ⟨rfl, rfl⟩

/-- Genesis 42:35 (Pym 69, 4460). -/
def v3_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .MemFinal],
    [.Mem, .Resh, .Yod, .Qof, .Yod, .MemFinal],
    [.Shin, .Qof, .Yod, .He, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Resh, .Vav, .Resh],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Bet, .Shin, .Qof, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Resh, .Resh, .Vav, .Tav],
    [.Kaf, .Samekh, .Pe, .Yod, .He, .MemFinal],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v3_87_pair : verseCount .Hebrew v3_87 = 69 ∧ verseTotal .Hebrew v3_87 = 4460 := ⟨rfl, rfl⟩

/-- Genesis 42:36 (Pym 68, 3945). -/
def v3_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Shin, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Tav, .Qof, .Het, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.He, .Yod, .Vav],
    [.Kaf, .Lamed, .Nun, .He]
  ]
theorem v3_88_pair : verseCount .Hebrew v3_88 = 68 ∧ verseTotal .Hebrew v3_88 = 3945 := ⟨rfl, rfl⟩

/-- Genesis 42:37 (Pym 71, 4196). -/
def v3_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v3_89_pair : verseCount .Hebrew v3_89 = 71 ∧ verseTotal .Hebrew v3_89 = 4196 := ⟨rfl, rfl⟩

/-- Genesis 42:38 (Pym 84, 5662). -/
def v3_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Nun, .Shin, .Alef, .Resh],
    [.Vav, .Qof, .Resh, .Alef, .He, .Vav],
    [.Alef, .Samekh, .Vav, .NunFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav, .Yod],
    [.Bet, .Yod, .Gimel, .Vav, .NunFinal],
    [.Shin, .Alef, .Vav, .Lamed, .He]
  ]
theorem v3_90_pair : verseCount .Hebrew v3_90 = 84 ∧ verseTotal .Hebrew v3_90 = 5662 := ⟨rfl, rfl⟩

/-- Genesis 43:1 (Pym 12, 602). -/
def v3_91 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Kaf, .Bet, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_91_pair : verseCount .Hebrew v3_91 = 12 ∧ verseTotal .Hebrew v3_91 = 602 := ⟨rfl, rfl⟩

/-- Genesis 43:2 (Pym 66, 4015). -/
def v3_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_92_pair : verseCount .Hebrew v3_92 = 66 ∧ verseTotal .Hebrew v3_92 = 4015 := ⟨rfl, rfl⟩

/-- Genesis 43:3 (Pym 57, 3168). -/
def v3_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Dalet],
    [.He, .Ayin, .Dalet],
    [.Bet, .Nun, .Vav],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v3_93_pair : verseCount .Hebrew v3_93 = 57 ∧ verseTotal .Hebrew v3_93 = 3168 := ⟨rfl, rfl⟩

/-- Genesis 43:4 (Pym 35, 2605). -/
def v3_94 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Shin, .KafFinal],
    [.Mem, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Nun, .Resh, .Dalet, .He],
    [.Vav, .Nun, .Shin, .Bet, .Resh, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_94_pair : verseCount .Hebrew v3_94 = 35 ∧ verseTotal .Hebrew v3_94 = 2605 := ⟨rfl, rfl⟩

/-- Genesis 43:5 (Pym 52, 3235). -/
def v3_95 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Mem, .Shin, .Lamed, .Het],
    [.Lamed, .Alef],
    [.Nun, .Resh, .Dalet],
    [.Kaf, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v3_95_pair : verseCount .Hebrew v3_95 = 52 ∧ verseTotal .Hebrew v3_95 = 3235 := ⟨rfl, rfl⟩

/-- Genesis 43:6 (Pym 38, 2205). -/
def v3_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .He],
    [.He, .Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Ayin, .Vav, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Het]
  ]
theorem v3_96_pair : verseCount .Hebrew v3_96 = 38 ∧ verseTotal .Hebrew v3_96 = 2205 := ⟨rfl, rfl⟩

/-- Genesis 43:7 (Pym 99, 4568). -/
def v3_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Shin, .Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Mem, .Vav, .Lamed, .Dalet, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Vav, .Dalet],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Het, .Yod],
    [.He, .Yod, .Shin],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Het],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Yod, .Dalet, .Vav, .Ayin],
    [.Nun, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_97_pair : verseCount .Hebrew v3_97 = 99 ∧ verseTotal .Hebrew v3_97 = 4568 := ⟨rfl, rfl⟩

/-- Genesis 43:8 (Pym 73, 3682). -/
def v3_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Shin, .Lamed, .Het, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Tav, .Yod],
    [.Vav, .Nun, .Qof, .Vav, .Mem, .He],
    [.Vav, .Nun, .Lamed, .Kaf, .He],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Vav, .Tav],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Tet, .Pe, .Nun, .Vav]
  ]
theorem v3_98_pair : verseCount .Hebrew v3_98 = 73 ∧ verseTotal .Hebrew v3_98 = 3682 := ⟨rfl, rfl⟩

/-- Genesis 43:9 (Pym 62, 3248). -/
def v3_99 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Resh, .Bet, .Nun, .Vav],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Tav, .Bet, .Qof, .Shin, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .He, .Tsadi, .Gimel, .Tav, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_99_pair : verseCount .Hebrew v3_99 = 62 ∧ verseTotal .Hebrew v3_99 = 3248 := ⟨rfl, rfl⟩

/-- Genesis 43:10 (Pym 30, 1763). -/
def v3_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Vav, .Lamed, .Alef],
    [.He, .Tav, .Mem, .He, .Mem, .He, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Shin, .Bet, .Nun, .Vav],
    [.Zayin, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v3_100_pair : verseCount .Hebrew v3_100 = 30 ∧ verseTotal .Hebrew v3_100 = 1763 := ⟨rfl, rfl⟩

/-- Genesis 43:11 (Pym 97, 5752). -/
def v3_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Kaf, .NunFinal],
    [.Alef, .Pe, .Vav, .Alef],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Qof, .Het, .Vav],
    [.Mem, .Zayin, .Mem, .Resh, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Mem, .Nun, .Het, .He],
    [.Mem, .Ayin, .Tet],
    [.Tsadi, .Resh, .Yod],
    [.Vav, .Mem, .Ayin, .Tet],
    [.Dalet, .Bet, .Shin],
    [.Nun, .Kaf, .Alef, .Tav],
    [.Vav, .Lamed, .Tet],
    [.Bet, .Tet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_101_pair : verseCount .Hebrew v3_101 = 97 ∧ verseTotal .Hebrew v3_101 = 5752 := ⟨rfl, rfl⟩

/-- Genesis 43:12 (Pym 60, 3888). -/
def v3_102 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Qof, .Het, .Vav],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Mem, .Vav, .Shin, .Bet],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Shin, .Yod, .Bet, .Vav],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Mem, .Shin, .Gimel, .He],
    [.He, .Vav, .Alef]
  ]
theorem v3_102_pair : verseCount .Hebrew v3_102 = 60 ∧ verseTotal .Hebrew v3_102 = 3888 := ⟨rfl, rfl⟩

/-- Genesis 43:13 (Pym 26, 1419). -/
def v3_103 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Vav, .Qof, .Vav, .Mem, .Vav],
    [.Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin]
  ]
theorem v3_103_pair : verseCount .Hebrew v3_103 = 26 ∧ verseTotal .Hebrew v3_103 = 1419 := ⟨rfl, rfl⟩

/-- Genesis 43:14 (Pym 69, 5485). -/
def v3_104 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Lamed, .Tav, .Yod],
    [.Shin, .Kaf, .Lamed, .Tav, .Yod]
  ]
theorem v3_104_pair : verseCount .Hebrew v3_104 = 69 ∧ verseTotal .Hebrew v3_104 = 5485 := ⟨rfl, rfl⟩

/-- Genesis 43:15 (Pym 75, 4008). -/
def v3_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Mem, .Shin, .Nun, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Het, .Vav],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v3_105_pair : verseCount .Hebrew v3_105 = 75 ∧ verseTotal .Hebrew v3_105 = 4008 := ⟨rfl, rfl⟩

/-- Genesis 43:16 (Pym 83, 5306). -/
def v3_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .Bet, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Tet, .Bet, .Het],
    [.Tet, .Bet, .Het],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Yod],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v3_106_pair : verseCount .Hebrew v3_106 = 83 ∧ verseTotal .Hebrew v3_106 = 5306 := ⟨rfl, rfl⟩

/-- Genesis 43:17 (Pym 43, 3335). -/
def v3_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v3_107_pair : verseCount .Hebrew v3_107 = 43 ∧ verseTotal .Hebrew v3_107 = 3335 := ⟨rfl, rfl⟩

/-- Genesis 43:18 (Pym 116, 7183). -/
def v3_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Shin, .Bet],
    [.Bet, .Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Vav, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Tav, .Gimel, .Lamed, .Lamed],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .He, .Tav, .Nun, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Resh, .Yod, .Nun, .Vav]
  ]
theorem v3_108_pair : verseCount .Hebrew v3_108 = 116 ∧ verseTotal .Hebrew v3_108 = 7183 := ⟨rfl, rfl⟩

/-- Genesis 43:19 (Pym 40, 3021). -/
def v3_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v3_109_pair : verseCount .Hebrew v3_109 = 40 ∧ verseTotal .Hebrew v3_109 = 3021 := ⟨rfl, rfl⟩

/-- Genesis 43:20 (Pym 32, 1852). -/
def v3_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Yod, .Resh, .Dalet, .Nun, .Vav],
    [.Bet, .Tav, .Het, .Lamed, .He],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_110_pair : verseCount .Hebrew v3_110 = 32 ∧ verseTotal .Hebrew v3_110 = 1852 := ⟨rfl, rfl⟩

/-- Genesis 43:21 (Pym 75, 5162). -/
def v3_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Vav, .NunFinal],
    [.Vav, .Nun, .Pe, .Tav, .Het, .He],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Vav],
    [.Kaf, .Samekh, .Pe, .Nun, .Vav],
    [.Bet, .Mem, .Shin, .Qof, .Lamed, .Vav],
    [.Vav, .Nun, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav]
  ]
theorem v3_111_pair : verseCount .Hebrew v3_111 = 75 ∧ verseTotal .Hebrew v3_111 = 5162 := ⟨rfl, rfl⟩

/-- Genesis 43:22 (Pym 50, 2995). -/
def v3_112 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Het, .Resh],
    [.He, .Vav, .Resh, .Dalet, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Lamed, .Shin, .Bet, .Resh],
    [.Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Nun, .Vav],
    [.Mem, .Yod],
    [.Shin, .MemFinal],
    [.Kaf, .Samekh, .Pe, .Nun, .Vav],
    [.Bet, .Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v3_112_pair : verseCount .Hebrew v3_112 = 50 ∧ verseTotal .Hebrew v3_112 = 2995 := ⟨rfl, rfl⟩

/-- Genesis 43:23 (Pym 81, 4578). -/
def v3_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Tet, .Mem, .Vav, .NunFinal],
    [.Bet, .Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Samekh, .Pe, .Kaf, .MemFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v3_113_pair : verseCount .Hebrew v3_113 = 81 ∧ verseTotal .Hebrew v3_113 = 4578 := ⟨rfl, rfl⟩

/-- Genesis 43:24 (Pym 59, 3865). -/
def v3_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Het, .Tsadi, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Samekh, .Pe, .Vav, .Alef],
    [.Lamed, .Het, .Mem, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v3_114_pair : verseCount .Hebrew v3_114 = 59 ∧ verseTotal .Hebrew v3_114 = 3865 := ⟨rfl, rfl⟩

/-- Genesis 43:25 (Pym 46, 2158). -/
def v3_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v3_115_pair : verseCount .Hebrew v3_115 = 46 ∧ verseTotal .Hebrew v3_115 = 2158 := ⟨rfl, rfl⟩

/-- Genesis 43:26 (Pym 53, 3224). -/
def v3_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v3_116_pair : verseCount .Hebrew v3_116 = 53 ∧ verseTotal .Hebrew v3_116 = 3224 := ⟨rfl, rfl⟩

/-- Genesis 43:27 (Pym 48, 3042). -/
def v3_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.He, .Zayin, .Qof, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.He, .Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Het, .Yod]
  ]
theorem v3_117_pair : verseCount .Hebrew v3_117 = 48 ∧ verseTotal .Hebrew v3_117 = 3042 := ⟨rfl, rfl⟩

/-- Genesis 43:28 (Pym 39, 1874). -/
def v3_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Het, .Yod],
    [.Vav, .Yod, .Qof, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v3_118_pair : verseCount .Hebrew v3_118 = 39 ∧ verseTotal .Hebrew v3_118 = 1874 := ⟨rfl, rfl⟩

/-- Genesis 43:29 (Pym 75, 3600). -/
def v3_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Nun, .KafFinal],
    [.Bet, .Nun, .Yod]
  ]
theorem v3_119_pair : verseCount .Hebrew v3_119 = 75 ∧ verseTotal .Hebrew v3_119 = 3600 := ⟨rfl, rfl⟩

/-- Genesis 43:30 (Pym 53, 2583). -/
def v3_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Mem, .Resh, .Vav],
    [.Resh, .Het, .Mem, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Lamed, .Bet, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Het, .Dalet, .Resh, .He],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Shin, .Mem, .He]
  ]
theorem v3_120_pair : verseCount .Hebrew v3_120 = 53 ∧ verseTotal .Hebrew v3_120 = 2583 := ⟨rfl, rfl⟩

/-- Genesis 43:31 (Pym 31, 1855). -/
def v3_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Het, .TsadiFinal],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Tav, .Alef, .Pe, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v3_121_pair : verseCount .Hebrew v3_121 = 31 ∧ verseTotal .Hebrew v3_121 = 1855 := ⟨rfl, rfl⟩

/-- Genesis 43:32 (Pym 87, 4002). -/
def v3_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Lamed, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav, .NunFinal],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_122_pair : verseCount .Hebrew v3_122 = 87 ∧ verseTotal .Hebrew v3_122 = 4002 := ⟨rfl, rfl⟩

/-- Genesis 43:33 (Pym 53, 4038). -/
def v3_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.He, .Bet, .Kaf, .Resh],
    [.Kaf, .Bet, .Kaf, .Resh, .Tav, .Vav],
    [.Vav, .He, .Tsadi, .Ayin, .Yod, .Resh],
    [.Kaf, .Tsadi, .Ayin, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Tav, .Mem, .He, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v3_123_pair : verseCount .Hebrew v3_123 = 53 ∧ verseTotal .Hebrew v3_123 = 4038 := ⟨rfl, rfl⟩

/-- Genesis 43:34 (Pym 61, 6241). -/
def v3_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Mem, .Shin, .Alef, .Tav],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Tav, .Resh, .Bet],
    [.Mem, .Shin, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Mem, .Mem, .Shin, .Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Yod, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Resh, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v3_124_pair : verseCount .Hebrew v3_124 = 61 ∧ verseTotal .Hebrew v3_124 = 6241 := ⟨rfl, rfl⟩

/-- Genesis 44:1 (Pym 70, 6699). -/
def v3_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .Het, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Kaf, .Lamed, .Vav, .NunFinal],
    [.Shin, .Alef, .Tav],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Vav]
  ]
theorem v3_125_pair : verseCount .Hebrew v3_125 = 70 ∧ verseTotal .Hebrew v3_125 = 6699 := ⟨rfl, rfl⟩

/-- Genesis 44:2 (Pym 60, 5157). -/
def v3_126 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Gimel, .Bet, .Yod, .Ayin, .Yod],
    [.Gimel, .Bet, .Yod, .Ayin],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v3_126_pair : verseCount .Hebrew v3_126 = 60 ∧ verseTotal .Hebrew v3_126 = 5157 := ⟨rfl, rfl⟩

/-- Genesis 44:3 (Pym 28, 1629). -/
def v3_127 : VerseOf .Hebrew := [
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .Vav, .Resh],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Vav],
    [.He, .Mem, .He],
    [.Vav, .Het, .Mem, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v3_127_pair : verseCount .Hebrew v3_127 = 28 ∧ verseTotal .Hebrew v3_127 = 1629 := ⟨rfl, rfl⟩

/-- Genesis 44:4 (Pym 87, 7172). -/
def v3_128 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.He, .Resh, .Het, .Yod, .Qof, .Vav],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Qof, .Vav, .MemFinal],
    [.Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Gimel, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Shin, .Lamed, .Mem, .Tav, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Tav, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v3_128_pair : verseCount .Hebrew v3_128 = 87 ∧ verseTotal .Hebrew v3_128 = 7172 := ⟨rfl, rfl⟩

/-- Genesis 44:5 (Pym 45, 4131). -/
def v3_129 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Nun, .Het, .Shin],
    [.Yod, .Nun, .Het, .Shin],
    [.Bet, .Vav],
    [.He, .Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal]
  ]
theorem v3_129_pair : verseCount .Hebrew v3_129 = 45 ∧ verseTotal .Hebrew v3_129 = 4131 := ⟨rfl, rfl⟩

/-- Genesis 44:6 (Pym 26, 1360). -/
def v3_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Gimel, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v3_130_pair : verseCount .Hebrew v3_130 = 26 ∧ verseTotal .Hebrew v3_130 = 1360 := ⟨rfl, rfl⟩

/-- Genesis 44:7 (Pym 54, 2261). -/
def v3_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v3_131_pair : verseCount .Hebrew v3_131 = 54 ∧ verseTotal .Hebrew v3_131 = 2261 := ⟨rfl, rfl⟩

/-- Genesis 44:8 (Pym 67, 3725). -/
def v3_132 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Bet, .Pe, .Yod],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Yod, .Nun, .Vav],
    [.He, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Nun, .Gimel, .Nun, .Bet],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Vav],
    [.Zayin, .He, .Bet]
  ]
theorem v3_132_pair : verseCount .Hebrew v3_132 = 67 ∧ verseTotal .Hebrew v3_132 = 3725 := ⟨rfl, rfl⟩

/-- Genesis 44:9 (Pym 42, 2126). -/
def v3_133 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Mem, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .He, .Yod, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_133_pair : verseCount .Hebrew v3_133 = 42 ∧ verseTotal .Hebrew v3_133 = 2126 := ⟨rfl, rfl⟩

/-- Genesis 44:10 (Pym 53, 3416). -/
def v3_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Nun, .Qof, .Yod, .MemFinal]
  ]
theorem v3_134_pair : verseCount .Hebrew v3_134 = 53 ∧ verseTotal .Hebrew v3_134 = 3416 := ⟨rfl, rfl⟩

/-- Genesis 44:11 (Pym 42, 4038). -/
def v3_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Vav, .Yod, .Vav, .Resh, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Pe, .Tav, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Mem, .Tav, .Het, .Tav, .Vav]
  ]
theorem v3_135_pair : verseCount .Hebrew v3_135 = 42 ∧ verseTotal .Hebrew v3_135 = 4038 := ⟨rfl, rfl⟩

/-- Genesis 44:12 (Pym 42, 1954). -/
def v3_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Pe, .Shin],
    [.Bet, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Het, .Lamed],
    [.Vav, .Bet, .Qof, .Tet, .NunFinal],
    [.Kaf, .Lamed, .He],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Yod, .Ayin],
    [.Bet, .Alef, .Mem, .Tav, .Het, .Tav],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v3_136_pair : verseCount .Hebrew v3_136 = 42 ∧ verseTotal .Hebrew v3_136 = 1954 := ⟨rfl, rfl⟩

/-- Genesis 44:13 (Pym 35, 2667). -/
def v3_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Ayin, .Vav],
    [.Shin, .Mem, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Samekh],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Het, .Mem, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Ayin, .Yod, .Resh, .He]
  ]
theorem v3_137_pair : verseCount .Hebrew v3_137 = 35 ∧ verseTotal .Hebrew v3_137 = 2667 := ⟨rfl, rfl⟩

/-- Genesis 44:14 (Pym 47, 1751). -/
def v3_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Bet, .Yod, .Tav, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v3_138_pair : verseCount .Hebrew v3_138 = 47 ∧ verseTotal .Hebrew v3_138 = 1751 := ⟨rfl, rfl⟩

/-- Genesis 44:15 (Pym 58, 4545). -/
def v3_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .He],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Het, .Shin],
    [.Yod, .Nun, .Het, .Shin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Mem, .Nun, .Yod]
  ]
theorem v3_139_pair : verseCount .Hebrew v3_139 = 58 ∧ verseTotal .Hebrew v3_139 = 4545 := ⟨rfl, rfl⟩

/-- Genesis 44:16 (Pym 93, 3505). -/
def v3_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .He],
    [.Nun, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Mem, .He],
    [.Nun, .Dalet, .Bet, .Resh],
    [.Vav, .Mem, .He],
    [.Nun, .Tsadi, .Tet, .Dalet, .Qof],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Nun, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Yod, .Ayin],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v3_140_pair : verseCount .Hebrew v3_140 = 93 ∧ verseTotal .Hebrew v3_140 = 3505 := ⟨rfl, rfl⟩

/-- Genesis 44:17 (Pym 71, 3935). -/
def v3_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Yod],
    [.Mem, .Ayin, .Shin, .Vav, .Tav],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Yod, .Ayin],
    [.Bet, .Yod, .Dalet, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_141_pair : verseCount .Hebrew v3_141 = 71 ∧ verseTotal .Hebrew v3_141 = 3935 := ⟨rfl, rfl⟩

/-- Genesis 44:18 (Pym 71, 2379). -/
def v3_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Het, .Resh],
    [.Alef, .Pe, .KafFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Kaf, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_142_pair : verseCount .Hebrew v3_142 = 71 ∧ verseTotal .Hebrew v3_142 = 2379 := ⟨rfl, rfl⟩

/-- Genesis 44:19 (Pym 30, 1584). -/
def v3_143 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Yod, .Shin],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Bet],
    [.Alef, .Vav],
    [.Alef, .Het]
  ]
theorem v3_143_pair : verseCount .Hebrew v3_143 = 30 ∧ verseTotal .Hebrew v3_143 = 1584 := ⟨rfl, rfl⟩

/-- Genesis 44:20 (Pym 65, 2628). -/
def v3_144 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Bet],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Yod, .Lamed, .Dalet],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Tav],
    [.Vav, .Yod, .Vav, .Tav, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Alef, .Bet, .Yod, .Vav],
    [.Alef, .He, .Bet, .Vav]
  ]
theorem v3_144_pair : verseCount .Hebrew v3_144 = 65 ∧ verseTotal .Hebrew v3_144 = 2628 := ⟨rfl, rfl⟩

/-- Genesis 44:21 (Pym 35, 1669). -/
def v3_145 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.He, .Vav, .Resh, .Dalet, .He, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Yod, .Mem, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v3_145_pair : verseCount .Hebrew v3_145 = 35 ∧ verseTotal .Hebrew v3_145 = 1669 := ⟨rfl, rfl⟩

/-- Genesis 44:22 (Pym 44, 2295). -/
def v3_146 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Lamed, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Mem, .Tav]
  ]
theorem v3_146_pair : verseCount .Hebrew v3_146 = 44 ∧ verseTotal .Hebrew v3_146 = 2295 := ⟨rfl, rfl⟩

/-- Genesis 44:23 (Pym 47, 3178). -/
def v3_147 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Dalet],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Pe, .Nun, .Yod]
  ]
theorem v3_147_pair : verseCount .Hebrew v3_147 = 47 ∧ verseTotal .Hebrew v3_147 = 3178 := ⟨rfl, rfl⟩

/-- Genesis 44:24 (Pym 36, 1148). -/
def v3_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Bet, .Yod],
    [.Vav, .Nun, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v3_148_pair : verseCount .Hebrew v3_148 = 36 ∧ verseTotal .Hebrew v3_148 = 1148 := ⟨rfl, rfl⟩

/-- Genesis 44:25 (Pym 26, 1398). -/
def v3_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Shin, .Bet, .Vav],
    [.Shin, .Bet, .Resh, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v3_149_pair : verseCount .Hebrew v3_149 = 26 ∧ verseTotal .Hebrew v3_149 = 1398 := ⟨rfl, rfl⟩

/-- Genesis 44:26 (Pym 77, 4470). -/
def v3_150 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Dalet, .Tav],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Dalet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Yod, .Nun, .Vav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v3_150_pair : verseCount .Hebrew v3_150 = 77 ∧ verseTotal .Hebrew v3_150 = 4470 := ⟨rfl, rfl⟩

/-- Genesis 44:27 (Pym 41, 2658). -/
def v3_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Bet, .Yod],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Yod],
    [.Alef, .Shin, .Tav, .Yod]
  ]
theorem v3_151_pair : verseCount .Hebrew v3_151 = 41 ∧ verseTotal .Hebrew v3_151 = 2658 := ⟨rfl, rfl⟩

/-- Genesis 44:28 (Pym 38, 2220). -/
def v3_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Tet, .Resh, .PeFinal],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.He, .Nun, .He]
  ]
theorem v3_152_pair : verseCount .Hebrew v3_152 = 38 ∧ verseTotal .Hebrew v3_152 = 2220 := ⟨rfl, rfl⟩

/-- Genesis 44:29 (Pym 49, 4161). -/
def v3_153 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Vav, .Qof, .Resh, .He, .Vav],
    [.Alef, .Samekh, .Vav, .NunFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav, .Yod],
    [.Bet, .Resh, .Ayin, .He],
    [.Shin, .Alef, .Lamed, .He]
  ]
theorem v3_153_pair : verseCount .Hebrew v3_153 = 49 ∧ verseTotal .Hebrew v3_153 = 4161 := ⟨rfl, rfl⟩

/-- Genesis 44:30 (Pym 46, 3050). -/
def v3_154 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Bet, .Alef, .Yod],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Qof, .Shin, .Vav, .Resh, .He],
    [.Bet, .Nun, .Pe, .Shin, .Vav]
  ]
theorem v3_154_pair : verseCount .Hebrew v3_154 = 46 ∧ verseTotal .Hebrew v3_154 = 3050 := ⟨rfl, rfl⟩

/-- Genesis 44:31 (Pym 58, 3549). -/
def v3_155 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Mem, .Tav],
    [.Vav, .He, .Vav, .Resh, .Yod, .Dalet, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Yod, .Bet, .Tav],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Gimel, .Vav, .NunFinal],
    [.Shin, .Alef, .Lamed, .He]
  ]
theorem v3_155_pair : verseCount .Hebrew v3_155 = 58 ∧ verseTotal .Hebrew v3_155 = 3549 := ⟨rfl, rfl⟩

/-- Genesis 44:32 (Pym 56, 2393). -/
def v3_156 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Ayin, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_156_pair : verseCount .Hebrew v3_156 = 56 ∧ verseTotal .Hebrew v3_156 = 2393 := ⟨rfl, rfl⟩

/-- Genesis 44:33 (Pym 42, 2820). -/
def v3_157 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Bet],
    [.Nun, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Tav, .Het, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Yod, .Ayin, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v3_157_pair : verseCount .Hebrew v3_157 = 42 ∧ verseTotal .Hebrew v3_157 = 2820 := ⟨rfl, rfl⟩

/-- Genesis 44:34 (Pym 48, 2735). -/
def v3_158 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .KafFinal],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Alef, .Tav, .Yod],
    [.Pe, .NunFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Resh, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v3_158_pair : verseCount .Hebrew v3_158 = 48 ∧ verseTotal .Hebrew v3_158 = 2735 := ⟨rfl, rfl⟩

/-- Genesis 45:1 (Pym 77, 3776). -/
def v3_159 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .He, .Tav, .Alef, .Pe, .Qof],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .Tav, .Vav, .Dalet, .Ayin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v3_159_pair : verseCount .Hebrew v3_159 = 77 ∧ verseTotal .Hebrew v3_159 = 3776 := ⟨rfl, rfl⟩

/-- Genesis 45:2 (Pym 36, 3042). -/
def v3_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Qof, .Lamed, .Vav],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_160_pair : verseCount .Hebrew v3_160 = 36 ∧ verseTotal .Hebrew v3_160 = 3042 := ⟨rfl, rfl⟩

/-- Genesis 45:3 (Pym 62, 2202). -/
def v3_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Ayin, .Vav, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Het, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Bet, .He, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v3_161_pair : verseCount .Hebrew v3_161 = 62 ∧ verseTotal .Hebrew v3_161 = 2202 := ⟨rfl, rfl⟩

/-- Genesis 45:4 (Pym 62, 3745). -/
def v3_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Gimel, .Shin, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v3_162_pair : verseCount .Hebrew v3_162 = 62 ∧ verseTotal .Hebrew v3_162 = 3745 := ⟨rfl, rfl⟩

/-- Genesis 45:5 (Pym 60, 3575). -/
def v3_163 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Tsadi, .Bet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Het, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Het, .Yod, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_163_pair : verseCount .Hebrew v3_163 = 60 ∧ verseTotal .Hebrew v3_163 = 3575 := ⟨rfl, rfl⟩

/-- Genesis 45:6 (Pym 47, 4039). -/
def v3_164 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.Shin, .Nun, .Tav, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Resh, .Yod, .Shin],
    [.Vav, .Qof, .Tsadi, .Yod, .Resh]
  ]
theorem v3_164_pair : verseCount .Hebrew v3_164 = 47 ∧ verseTotal .Hebrew v3_164 = 4039 := ⟨rfl, rfl⟩

/-- Genesis 45:7 (Pym 54, 3161). -/
def v3_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Lamed, .Yod, .Tet, .He],
    [.Gimel, .Dalet, .Lamed, .He]
  ]
theorem v3_165_pair : verseCount .Hebrew v3_165 = 54 ∧ verseTotal .Hebrew v3_165 = 3161 := ⟨rfl, rfl⟩

/-- Genesis 45:8 (Pym 71, 4861). -/
def v3_166 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.He, .Nun, .He],
    [.Kaf, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Nun, .Yod],
    [.Lamed, .Alef, .Bet],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_166_pair : verseCount .Hebrew v3_166 = 71 ∧ verseTotal .Hebrew v3_166 = 4861 := ⟨rfl, rfl⟩

/-- Genesis 45:9 (Pym 69, 3467). -/
def v3_167 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh, .Vav],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Bet, .Nun, .KafFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Shin, .Mem, .Nun, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Resh, .Dalet, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet]
  ]
theorem v3_167_pair : verseCount .Hebrew v3_167 = 69 ∧ verseTotal .Hebrew v3_167 = 3467 := ⟨rfl, rfl⟩

/-- Genesis 45:10 (Pym 58, 3890). -/
def v3_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v3_168_pair : verseCount .Hebrew v3_168 = 58 ∧ verseTotal .Hebrew v3_168 = 3890 := ⟨rfl, rfl⟩

/-- Genesis 45:11 (Pym 49, 4894). -/
def v3_169 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed, .Kaf, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Resh, .Ayin, .Bet],
    [.Pe, .NunFinal],
    [.Tav, .Vav, .Resh, .Shin],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v3_169_pair : verseCount .Hebrew v3_169 = 49 ∧ verseTotal .Hebrew v3_169 = 4894 := ⟨rfl, rfl⟩

/-- Genesis 45:12 (Pym 42, 1672). -/
def v3_170 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Het, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Pe, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_170_pair : verseCount .Hebrew v3_170 = 42 ∧ verseTotal .Hebrew v3_170 = 1672 := ⟨rfl, rfl⟩

/-- Genesis 45:13 (Pym 59, 4811). -/
def v3_171 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Dalet, .Tav, .MemFinal],
    [.Lamed, .Alef, .Bet, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Bet, .Vav, .Dalet, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Vav, .Mem, .He, .Resh, .Tav, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .He]
  ]
theorem v3_171_pair : verseCount .Hebrew v3_171 = 59 ∧ verseTotal .Hebrew v3_171 = 4811 := ⟨rfl, rfl⟩

/-- Genesis 45:14 (Pym 41, 1346). -/
def v3_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .Vav]
  ]
theorem v3_172_pair : verseCount .Hebrew v3_172 = 41 ∧ verseTotal .Hebrew v3_172 = 1346 := ⟨rfl, rfl⟩

/-- Genesis 45:15 (Pym 39, 1703). -/
def v3_173 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Shin, .Qof],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_173_pair : verseCount .Hebrew v3_173 = 39 ∧ verseTotal .Hebrew v3_173 = 1703 := ⟨rfl, rfl⟩

/-- Genesis 45:16 (Pym 54, 2597). -/
def v3_174 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Lamed],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Vav],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v3_174_pair : verseCount .Hebrew v3_174 = 54 ∧ verseTotal .Hebrew v3_174 = 2597 := ⟨rfl, rfl⟩

/-- Genesis 45:17 (Pym 57, 3329). -/
def v3_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Tet, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Resh, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Bet, .Alef, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v3_175_pair : verseCount .Hebrew v3_175 = 57 ∧ verseTotal .Hebrew v3_175 = 3329 := ⟨rfl, rfl⟩

/-- Genesis 45:18 (Pym 61, 3970). -/
def v3_176 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Tet, .Vav, .Bet],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Het, .Lamed, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_176_pair : verseCount .Hebrew v3_176 = 61 ∧ verseTotal .Hebrew v3_176 = 3970 := ⟨rfl, rfl⟩

/-- Genesis 45:19 (Pym 65, 5486). -/
def v3_177 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tsadi, .Vav, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Lamed, .Tet, .Pe, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal]
  ]
theorem v3_177_pair : verseCount .Hebrew v3_177 = 65 ∧ verseTotal .Hebrew v3_177 = 5486 := ⟨rfl, rfl⟩

/-- Genesis 45:20 (Pym 39, 1785). -/
def v3_178 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Nun, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Samekh],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v3_178_pair : verseCount .Hebrew v3_178 = 39 ∧ verseTotal .Hebrew v3_178 = 1785 := ⟨rfl, rfl⟩

/-- Genesis 45:21 (Pym 53, 3710). -/
def v3_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Tsadi, .Dalet, .He],
    [.Lamed, .Dalet, .Resh, .KafFinal]
  ]
theorem v3_179_pair : verseCount .Hebrew v3_179 = 53 ∧ verseTotal .Hebrew v3_179 = 3710 := ⟨rfl, rfl⟩

/-- Genesis 45:22 (Pym 52, 5822). -/
def v3_180 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Het, .Lamed, .Pe, .Vav, .Tav],
    [.Shin, .Mem, .Lamed, .Tav],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Het, .Lamed, .Pe, .Tav],
    [.Shin, .Mem, .Lamed, .Tav]
  ]
theorem v3_180_pair : verseCount .Hebrew v3_180 = 52 ∧ verseTotal .Hebrew v3_180 = 5822 := ⟨rfl, rfl⟩

/-- Genesis 45:23 (Pym 68, 5408). -/
def v3_181 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Shin, .Lamed, .Het],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Resh, .He],
    [.Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Mem, .Tet, .Vav, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Alef, .Tav, .Nun, .Tav],
    [.Nun, .Shin, .Alef, .Tav],
    [.Bet, .Resh],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Vav, .Mem, .Zayin, .Vav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Dalet, .Resh, .KafFinal]
  ]
theorem v3_181_pair : verseCount .Hebrew v3_181 = 68 ∧ verseTotal .Hebrew v3_181 = 5408 := ⟨rfl, rfl⟩

/-- Genesis 45:24 (Pym 36, 2058). -/
def v3_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Gimel, .Zayin, .Vav],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v3_182_pair : verseCount .Hebrew v3_182 = 36 ∧ verseTotal .Hebrew v3_182 = 2058 := ⟨rfl, rfl⟩

/-- Genesis 45:25 (Pym 34, 1319). -/
def v3_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v3_183_pair : verseCount .Hebrew v3_183 = 34 ∧ verseTotal .Hebrew v3_183 = 1319 := ⟨rfl, rfl⟩

/-- Genesis 45:26 (Pym 59, 2110). -/
def v3_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Het, .Yod],
    [.Vav, .Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Gimel],
    [.Lamed, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal]
  ]
theorem v3_184_pair : verseCount .Hebrew v3_184 = 59 ∧ verseTotal .Hebrew v3_184 = 2110 := ⟨rfl, rfl⟩

/-- Genesis 45:27 (Pym 77, 6024). -/
def v3_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Tav, .Het, .Yod],
    [.Resh, .Vav, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v3_185_pair : verseCount .Hebrew v3_185 = 77 ∧ verseTotal .Hebrew v3_185 = 6024 := ⟨rfl, rfl⟩

/-- Genesis 45:28 (Pym 42, 2334). -/
def v3_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Yod],
    [.Alef, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Resh, .Alef, .Nun, .Vav],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v3_186_pair : verseCount .Hebrew v3_186 = 42 ∧ verseTotal .Hebrew v3_186 = 2334 := ⟨rfl, rfl⟩

/-- Genesis 46:1 (Pym 51, 2282). -/
def v3_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Alef, .Resh, .He],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Zayin, .Bet, .Het],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v3_187_pair : verseCount .Hebrew v3_187 = 51 ∧ verseTotal .Hebrew v3_187 = 2282 := ⟨rfl, rfl⟩

/-- Genesis 46:2 (Pym 48, 2630). -/
def v3_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Resh, .Alef, .Tav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v3_188_pair : verseCount .Hebrew v3_188 = 48 ∧ verseTotal .Hebrew v3_188 = 2630 := ⟨rfl, rfl⟩

/-- Genesis 46:3 (Pym 53, 2562). -/
def v3_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Resh, .Dalet, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Yod, .Mem, .KafFinal],
    [.Shin, .MemFinal]
  ]
theorem v3_189_pair : verseCount .Hebrew v3_189 = 53 ∧ verseTotal .Hebrew v3_189 = 2562 := ⟨rfl, rfl⟩

/-- Genesis 46:4 (Pym 49, 2319). -/
def v3_190 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Resh, .Dalet],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Yod, .Shin, .Yod, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v3_190_pair : verseCount .Hebrew v3_190 = 49 ∧ verseTotal .Hebrew v3_190 = 2319 := ⟨rfl, rfl⟩

/-- Genesis 46:5 (Pym 76, 6711). -/
def v3_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tet, .Pe, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Bet, .Ayin, .Gimel, .Lamed, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_191_pair : verseCount .Hebrew v3_191 = 76 ∧ verseTotal .Hebrew v3_191 = 6711 := ⟨rfl, rfl⟩

/-- Genesis 46:6 (Pym 61, 4597). -/
def v3_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Kaf, .Vav, .Shin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Shin, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_192_pair : verseCount .Hebrew v3_192 = 61 ∧ verseTotal .Hebrew v3_192 = 4597 := ⟨rfl, rfl⟩

/-- Genesis 46:7 (Pym 49, 2760). -/
def v3_193 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.He, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v3_193_pair : verseCount .Hebrew v3_193 = 49 ∧ verseTotal .Hebrew v3_193 = 2760 := ⟨rfl, rfl⟩

/-- Genesis 46:8 (Pym 48, 2753). -/
def v3_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Kaf, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal]
  ]
theorem v3_194_pair : verseCount .Hebrew v3_194 = 48 ∧ verseTotal .Hebrew v3_194 = 2753 := ⟨rfl, rfl⟩

/-- Genesis 46:9 (Pym 29, 1170). -/
def v3_195 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Pe, .Lamed, .Vav, .Alef],
    [.Vav, .Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod]
  ]
theorem v3_195_pair : verseCount .Hebrew v3_195 = 29 ∧ verseTotal .Hebrew v3_195 = 1170 := ⟨rfl, rfl⟩

/-- Genesis 46:10 (Pym 46, 2153). -/
def v3_196 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Yod, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .He, .Dalet],
    [.Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Vav, .Tsadi, .Het, .Resh],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod, .Tav]
  ]
theorem v3_196_pair : verseCount .Hebrew v3_196 = 46 ∧ verseTotal .Hebrew v3_196 = 2153 := ⟨rfl, rfl⟩

/-- Genesis 46:11 (Pym 20, 1634). -/
def v3_197 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod]
  ]
theorem v3_197_pair : verseCount .Hebrew v3_197 = 20 ∧ verseTotal .Hebrew v3_197 = 1634 := ⟨rfl, rfl⟩

/-- Genesis 46:12 (Pym 68, 3654). -/
def v3_198 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Resh],
    [.Vav, .Alef, .Vav, .Nun, .NunFinal],
    [.Vav, .Shin, .Lamed, .He],
    [.Vav, .Pe, .Resh, .TsadiFinal],
    [.Vav, .Zayin, .Resh, .Het],
    [.Vav, .Yod, .Mem, .Tav],
    [.Ayin, .Resh],
    [.Vav, .Alef, .Vav, .Nun, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Het, .Mem, .Vav, .Lamed]
  ]
theorem v3_198_pair : verseCount .Hebrew v3_198 = 68 ∧ verseTotal .Hebrew v3_198 = 3654 := ⟨rfl, rfl⟩

/-- Genesis 46:13 (Pym 27, 2127). -/
def v3_199 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Tav, .Vav, .Lamed, .Ayin],
    [.Vav, .Pe, .Vav, .He],
    [.Vav, .Yod, .Vav, .Bet],
    [.Vav, .Shin, .Mem, .Resh, .Vav, .NunFinal]
  ]
theorem v3_199_pair : verseCount .Hebrew v3_199 = 27 ∧ verseTotal .Hebrew v3_199 = 2127 := ⟨rfl, rfl⟩

/-- Genesis 46:14 (Pym 23, 605). -/
def v3_200 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Samekh, .Resh, .Dalet],
    [.Vav, .Alef, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Lamed, .Alef, .Lamed]
  ]
theorem v3_200_pair : verseCount .Hebrew v3_200 = 23 ∧ verseTotal .Hebrew v3_200 = 605 := ⟨rfl, rfl⟩

/-- Genesis 46:15 (Pym 63, 4501). -/
def v3_201 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Yod, .Nun, .He],
    [.Bet, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .Vav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin]
  ]
theorem v3_201_pair : verseCount .Hebrew v3_201 = 63 ∧ verseTotal .Hebrew v3_201 = 4501 := ⟨rfl, rfl⟩

/-- Genesis 46:16 (Pym 39, 1608). -/
def v3_202 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Tsadi, .Pe, .Yod, .Vav, .NunFinal],
    [.Vav, .Het, .Gimel, .Yod],
    [.Shin, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Tsadi, .Bet, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Vav, .Alef, .Resh, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .Resh, .Alef, .Lamed, .Yod]
  ]
theorem v3_202_pair : verseCount .Hebrew v3_202 = 39 ∧ verseTotal .Hebrew v3_202 = 1608 := ⟨rfl, rfl⟩

/-- Genesis 46:17 (Pym 54, 3291). -/
def v3_203 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Nun, .He],
    [.Vav, .Yod, .Shin, .Vav, .He],
    [.Vav, .Yod, .Shin, .Vav, .Yod],
    [.Vav, .Bet, .Resh, .Yod, .Ayin, .He],
    [.Vav, .Shin, .Resh, .Het],
    [.Alef, .Het, .Tav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Resh, .Yod, .Ayin, .He],
    [.Het, .Bet, .Resh],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .Alef, .Lamed]
  ]
theorem v3_203_pair : verseCount .Hebrew v3_203 = 54 ∧ verseTotal .Hebrew v3_203 = 3291 := ⟨rfl, rfl⟩

/-- Genesis 46:18 (Pym 49, 4471). -/
def v3_204 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Zayin, .Lamed, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Lamed, .Alef, .He],
    [.Bet, .Tav, .Vav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Nun, .Pe, .Shin]
  ]
theorem v3_204_pair : verseCount .Hebrew v3_204 = 49 ∧ verseTotal .Hebrew v3_204 = 4471 := ⟨rfl, rfl⟩

/-- Genesis 46:19 (Pym 23, 1497). -/
def v3_205 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Resh, .Het, .Lamed],
    [.Alef, .Shin, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v3_205_pair : verseCount .Hebrew v3_205 = 23 ∧ verseTotal .Hebrew v3_205 = 1497 := ⟨rfl, rfl⟩

/-- Genesis 46:20 (Pym 60, 4529). -/
def v3_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Alef, .Samekh, .Nun, .Tav],
    [.Bet, .Tav],
    [.Pe, .Vav, .Tet, .Yod],
    [.Pe, .Resh, .Ayin],
    [.Kaf, .He, .NunFinal],
    [.Alef, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v3_206_pair : verseCount .Hebrew v3_206 = 60 ∧ verseTotal .Hebrew v3_206 = 4529 := ⟨rfl, rfl⟩

/-- Genesis 46:21 (Pym 49, 2360). -/
def v3_207 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Bet, .Lamed, .Ayin],
    [.Vav, .Bet, .Kaf, .Resh],
    [.Vav, .Alef, .Shin, .Bet, .Lamed],
    [.Gimel, .Resh, .Alef],
    [.Vav, .Nun, .Ayin, .Mem, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Vav, .Resh, .Alef, .Shin],
    [.Mem, .Pe, .Yod, .MemFinal],
    [.Vav, .Het, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Dalet]
  ]
theorem v3_207_pair : verseCount .Hebrew v3_207 = 49 ∧ verseTotal .Hebrew v3_207 = 2360 := ⟨rfl, rfl⟩

/-- Genesis 46:22 (Pym 33, 2421). -/
def v3_208 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Het, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh]
  ]
theorem v3_208_pair : verseCount .Hebrew v3_208 = 33 ∧ verseTotal .Hebrew v3_208 = 2421 := ⟨rfl, rfl⟩

/-- Genesis 46:23 (Pym 10, 480). -/
def v3_209 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Dalet, .NunFinal],
    [.Het, .Shin, .Yod, .MemFinal]
  ]
theorem v3_209_pair : verseCount .Hebrew v3_209 = 10 ∧ verseTotal .Hebrew v3_209 = 480 := ⟨rfl, rfl⟩

/-- Genesis 46:24 (Pym 27, 1534). -/
def v3_210 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Yod, .Het, .Tsadi, .Alef, .Lamed],
    [.Vav, .Gimel, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Resh],
    [.Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v3_210_pair : verseCount .Hebrew v3_210 = 27 ∧ verseTotal .Hebrew v3_210 = 1534 := ⟨rfl, rfl⟩

/-- Genesis 46:25 (Pym 49, 3845). -/
def v3_211 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Lamed, .He, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Lamed, .Resh, .Het, .Lamed],
    [.Bet, .Tav, .Vav],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Shin, .Bet, .Ayin, .He]
  ]
theorem v3_211_pair : verseCount .Hebrew v3_211 = 49 ∧ verseTotal .Hebrew v3_211 = 3845 := ⟨rfl, rfl⟩

/-- Genesis 46:26 (Pym 55, 3858). -/
def v3_212 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.He, .Bet, .Alef, .He],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Yod, .Resh, .Kaf, .Vav],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.Nun, .Shin, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin]
  ]
theorem v3_212_pair : verseCount .Hebrew v3_212 = 55 ∧ verseTotal .Hebrew v3_212 = 3858 := ⟨rfl, rfl⟩

/-- Genesis 46:27 (Pym 58, 3946). -/
def v3_213 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Bet, .Alef, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v3_213_pair : verseCount .Hebrew v3_213 = 58 ∧ verseTotal .Hebrew v3_213 = 3946 := ⟨rfl, rfl⟩

/-- Genesis 46:28 (Pym 48, 2987). -/
def v3_214 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .He, .Vav, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Gimel, .Shin, .Nun, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Gimel, .Shin, .NunFinal]
  ]
theorem v3_214_pair : verseCount .Hebrew v3_214 = 48 ∧ verseTotal .Hebrew v3_214 = 2987 := ⟨rfl, rfl⟩

/-- Genesis 46:29 (Pym 72, 4200). -/
def v3_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Gimel, .Shin, .Nun, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .Vav],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v3_215_pair : verseCount .Hebrew v3_215 = 72 ∧ verseTotal .Hebrew v3_215 = 4200 := ⟨rfl, rfl⟩

/-- Genesis 46:30 (Pym 48, 3177). -/
def v3_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Mem, .Vav, .Tav, .He],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Resh, .Alef, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Ayin, .Vav, .Dalet, .KafFinal],
    [.Het, .Yod]
  ]
theorem v3_216_pair : verseCount .Hebrew v3_216 = 48 ∧ verseTotal .Hebrew v3_216 = 3177 := ⟨rfl, rfl⟩

/-- Genesis 46:31 (Pym 76, 3240). -/
def v3_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Het, .Yod],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v3_217_pair : verseCount .Hebrew v3_217 = 76 ∧ verseTotal .Hebrew v3_217 = 3240 := ⟨rfl, rfl⟩

/-- Genesis 46:32 (Pym 50, 2631). -/
def v3_218 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Ayin, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.He, .Yod, .Vav],
    [.Vav, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Bet, .Yod, .Alef, .Vav]
  ]
theorem v3_218_pair : verseCount .Hebrew v3_218 = 50 ∧ verseTotal .Hebrew v3_218 = 2631 := ⟨rfl, rfl⟩

/-- Genesis 46:33 (Pym 29, 1584). -/
def v3_219 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Mem, .Ayin, .Shin, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_219_pair : verseCount .Hebrew v3_219 = 29 ∧ verseTotal .Hebrew v3_219 = 1584 := ⟨rfl, rfl⟩

/-- Genesis 46:34 (Pym 87, 6415). -/
def v3_220 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.He, .Yod, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .He],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v3_220_pair : verseCount .Hebrew v3_220 = 87 ∧ verseTotal .Hebrew v3_220 = 6415 := ⟨rfl, rfl⟩

/-- Genesis 47:1 (Pym 70, 3322). -/
def v3_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Het, .Yod],
    [.Vav, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal]
  ]
theorem v3_221_pair : verseCount .Hebrew v3_221 = 70 ∧ verseTotal .Hebrew v3_221 = 3322 := ⟨rfl, rfl⟩

/-- Genesis 47:2 (Pym 34, 1832). -/
def v3_222 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Tsadi, .He],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Qof, .Het],
    [.Het, .Mem, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Gimel, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_222_pair : verseCount .Hebrew v3_222 = 34 ∧ verseTotal .Hebrew v3_222 = 1832 := ⟨rfl, rfl⟩

/-- Genesis 47:3 (Pym 62, 3040). -/
def v3_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .He],
    [.Mem, .Ayin, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Resh, .Ayin, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v3_223_pair : verseCount .Hebrew v3_223 = 62 ∧ verseTotal .Hebrew v3_223 = 3040 := ⟨rfl, rfl⟩

/-- Genesis 47:4 (Pym 85, 4872). -/
def v3_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.He, .Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Shin, .Bet, .Vav],
    [.Nun, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal]
  ]
theorem v3_224_pair : verseCount .Hebrew v3_224 = 85 ∧ verseTotal .Hebrew v3_224 = 4872 := ⟨rfl, rfl⟩

/-- Genesis 47:5 (Pym 35, 1218). -/
def v3_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v3_225_pair : verseCount .Hebrew v3_225 = 35 ∧ verseTotal .Hebrew v3_225 = 1218 := ⟨rfl, rfl⟩

/-- Genesis 47:6 (Pym 91, 6819). -/
def v3_226 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Mem, .Yod, .Tet, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Vav, .Shin, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Vav, .Yod, .Shin],
    [.Bet, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Mem, .Qof, .Nun, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Yod]
  ]
theorem v3_226_pair : verseCount .Hebrew v3_226 = 91 ∧ verseTotal .Hebrew v3_226 = 6819 := ⟨rfl, rfl⟩

/-- Genesis 47:7 (Pym 48, 2619). -/
def v3_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_227_pair : verseCount .Hebrew v3_227 = 48 ∧ verseTotal .Hebrew v3_227 = 2619 := ⟨rfl, rfl⟩

/-- Genesis 47:8 (Pym 28, 1358). -/
def v3_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Mem, .He],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v3_228_pair : verseCount .Hebrew v3_228 = 28 ∧ verseTotal .Hebrew v3_228 = 1358 := ⟨rfl, rfl⟩

/-- Genesis 47:9 (Pym 92, 5889). -/
def v3_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Mem, .Gimel, .Vav, .Resh, .Yod],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Resh, .Ayin, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Shin, .Yod, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Alef, .Bet, .Tav, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Mem, .Gimel, .Vav, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v3_229_pair : verseCount .Hebrew v3_229 = 92 ∧ verseTotal .Hebrew v3_229 = 5889 := ⟨rfl, rfl⟩

/-- Genesis 47:10 (Pym 28, 1848). -/
def v3_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_230_pair : verseCount .Hebrew v3_230 = 28 ∧ verseTotal .Hebrew v3_230 = 1848 := ⟨rfl, rfl⟩

/-- Genesis 47:11 (Pym 71, 4626). -/
def v3_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Het, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Yod, .Tet, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Ayin, .Mem, .Samekh, .Samekh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_231_pair : verseCount .Hebrew v3_231 = 71 ∧ verseTotal .Hebrew v3_231 = 4626 := ⟨rfl, rfl⟩

/-- Genesis 47:12 (Pym 44, 2304). -/
def v3_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.He, .Tet, .PeFinal]
  ]
theorem v3_232_pair : verseCount .Hebrew v3_232 = 44 ∧ verseTotal .Hebrew v3_232 = 2304 := ⟨rfl, rfl⟩

/-- Genesis 47:13 (Pym 54, 2927). -/
def v3_233 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.He, .Resh, .Ayin, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Lamed, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet]
  ]
theorem v3_233_pair : verseCount .Hebrew v3_233 = 54 ∧ verseTotal .Hebrew v3_233 = 2927 := ⟨rfl, rfl⟩

/-- Genesis 47:14 (Pym 76, 5390). -/
def v3_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Qof, .Tet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Shin, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Shin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v3_234_pair : verseCount .Hebrew v3_234 = 76 ∧ verseTotal .Hebrew v3_234 = 5390 := ⟨rfl, rfl⟩

/-- Genesis 47:15 (Pym 77, 3933). -/
def v3_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Bet, .He],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Lamed, .Mem, .He],
    [.Nun, .Mem, .Vav, .Tav],
    [.Nun, .Gimel, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v3_235_pair : verseCount .Hebrew v3_235 = 77 ∧ verseTotal .Hebrew v3_235 = 3933 := ⟨rfl, rfl⟩

/-- Genesis 47:16 (Pym 41, 1842). -/
def v3_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Bet, .Vav],
    [.Mem, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Mem, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v3_236_pair : verseCount .Hebrew v3_236 = 41 ∧ verseTotal .Hebrew v3_236 = 1842 := ⟨rfl, rfl⟩

/-- Genesis 47:17 (Pym 93, 3868). -/
def v3_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Het, .MemFinal],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Qof, .Nun, .He],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Mem, .Qof, .Nun, .He],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Bet, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .He, .Lamed, .MemFinal],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .He, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Vav, .Alef]
  ]
theorem v3_237_pair : verseCount .Hebrew v3_237 = 93 ∧ verseTotal .Hebrew v3_237 = 3868 := ⟨rfl, rfl⟩

/-- Genesis 47:18 (Pym 108, 6246). -/
def v3_238 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .MemFinal],
    [.He, .Shin, .Nun, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Het, .Dalet],
    [.Mem, .Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .MemFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Qof, .Nun, .He],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Gimel, .Vav, .Yod, .Tav, .Nun, .Vav],
    [.Vav, .Alef, .Dalet, .Mem, .Tav, .Nun, .Vav]
  ]
theorem v3_238_pair : verseCount .Hebrew v3_238 = 108 ∧ verseTotal .Hebrew v3_238 = 6246 := ⟨rfl, rfl⟩

/-- Genesis 47:19 (Pym 104, 6449). -/
def v3_239 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Nun, .Mem, .Vav, .Tav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Dalet, .Mem, .Tav, .Nun, .Vav],
    [.Qof, .Nun, .He],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav, .Nun, .Vav],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .He, .Yod, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Dalet, .Mem, .Tav, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Tav, .NunFinal],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Vav, .Tav],
    [.Vav, .He, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .MemFinal]
  ]
theorem v3_239_pair : verseCount .Hebrew v3_239 = 104 ∧ verseTotal .Hebrew v3_239 = 6449 := ⟨rfl, rfl⟩

/-- Genesis 47:20 (Pym 70, 4954). -/
def v3_240 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .NunFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Dalet, .He, .Vav],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_240_pair : verseCount .Hebrew v3_240 = 70 ∧ verseTotal .Hebrew v3_240 = 4954 := ⟨rfl, rfl⟩

/-- Genesis 47:21 (Pym 39, 2503). -/
def v3_241 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He, .Vav]
  ]
theorem v3_241_pair : verseCount .Hebrew v3_241 = 39 ∧ verseTotal .Hebrew v3_241 = 2503 := ⟨rfl, rfl⟩

/-- Genesis 47:22 (Pym 74, 5546). -/
def v3_242 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Dalet, .Mem, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Qof, .Nun, .He],
    [.Kaf, .Yod],
    [.Het, .Qof],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Het, .Qof, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal]
  ]
theorem v3_242_pair : verseCount .Hebrew v3_242 = 74 ∧ verseTotal .Hebrew v3_242 = 5546 := ⟨rfl, rfl⟩

/-- Genesis 47:23 (Pym 64, 4555). -/
def v3_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .NunFinal],
    [.Qof, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.He, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Vav, .Zayin, .Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v3_243_pair : verseCount .Hebrew v3_243 = 64 ∧ verseTotal .Hebrew v3_243 = 4555 := ⟨rfl, rfl⟩

/-- Genesis 47:24 (Pym 78, 5749). -/
def v3_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Het, .Mem, .Yod, .Shin, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.He, .Yod, .Dalet, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Zayin, .Resh, .Ayin],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Lamed, .Alef, .Kaf, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Tet, .Pe, .Kaf, .MemFinal]
  ]
theorem v3_244_pair : verseCount .Hebrew v3_244 = 78 ∧ verseTotal .Hebrew v3_244 = 5749 := ⟨rfl, rfl⟩

/-- Genesis 47:25 (Pym 43, 1786). -/
def v3_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Het, .Yod, .Tav, .Nun, .Vav],
    [.Nun, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .He, .Yod, .Yod, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_245_pair : verseCount .Hebrew v3_245 = 43 ∧ verseTotal .Hebrew v3_245 = 1786 := ⟨rfl, rfl⟩

/-- Genesis 47:26 (Pym 70, 4683). -/
def v3_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Het, .Qof],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Lamed, .Het, .Mem, .Shin],
    [.Resh, .Qof],
    [.Alef, .Dalet, .Mem, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v3_246_pair : verseCount .Hebrew v3_246 = 70 ∧ verseTotal .Hebrew v3_246 = 4683 := ⟨rfl, rfl⟩

/-- Genesis 47:27 (Pym 46, 2794). -/
def v3_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Vav, .Yod, .Alef, .Het, .Zayin, .Vav],
    [.Bet, .He],
    [.Vav, .Yod, .Pe, .Resh, .Vav],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_247_pair : verseCount .Hebrew v3_247 = 46 ∧ verseTotal .Hebrew v3_247 = 2794 := ⟨rfl, rfl⟩

/-- Genesis 47:28 (Pym 66, 4761). -/
def v3_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Mem, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v3_248_pair : verseCount .Hebrew v3_248 = 66 ∧ verseTotal .Hebrew v3_248 = 4761 := ⟨rfl, rfl⟩

/-- Genesis 47:29 (Pym 103, 7276). -/
def v3_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Yod, .MemFinal],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .Resh, .Kaf, .Yod],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Qof, .Bet, .Resh, .Nun, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_249_pair : verseCount .Hebrew v3_249 = 103 ∧ verseTotal .Hebrew v3_249 = 7276 := ⟨rfl, rfl⟩

/-- Genesis 47:30 (Pym 56, 4970). -/
def v3_250 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod],
    [.Vav, .Nun, .Shin, .Alef, .Tav, .Nun, .Yod],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Qof, .Bet, .Resh, .Tav, .Nun, .Yod],
    [.Bet, .Qof, .Bet, .Resh, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal]
  ]
theorem v3_250_pair : verseCount .Hebrew v3_250 = 56 ∧ verseTotal .Hebrew v3_250 = 4970 := ⟨rfl, rfl⟩

/-- Genesis 47:31 (Pym 39, 3034). -/
def v3_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Mem, .Tet, .He]
  ]
theorem v3_251_pair : verseCount .Hebrew v3_251 = 39 ∧ verseTotal .Hebrew v3_251 = 3034 := ⟨rfl, rfl⟩

/-- Genesis 48:1 (Pym 68, 3734). -/
def v3_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Nun, .He],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Het, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v3_252_pair : verseCount .Hebrew v3_252 = 68 ∧ verseTotal .Hebrew v3_252 = 3734 := ⟨rfl, rfl⟩

/-- Genesis 48:2 (Pym 51, 2393). -/
def v3_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Nun, .KafFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Tav, .Het, .Zayin, .Qof],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tet, .He]
  ]
theorem v3_253_pair : verseCount .Hebrew v3_253 = 51 ∧ verseTotal .Hebrew v3_253 = 2393 := ⟨rfl, rfl⟩

/-- Genesis 48:3 (Pym 47, 2445). -/
def v3_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Bet, .Lamed, .Vav, .Zayin],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .Yod]
  ]
theorem v3_254_pair : verseCount .Hebrew v3_254 = 47 ∧ verseTotal .Hebrew v3_254 = 2445 := ⟨rfl, rfl⟩

/-- Genesis 48:4 (Pym 70, 5711). -/
def v3_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Pe, .Resh, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Qof, .He, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Alef, .Het, .Zayin, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v3_255_pair : verseCount .Hebrew v3_255 = 70 ∧ verseTotal .Hebrew v3_255 = 5711 := ⟨rfl, rfl⟩

/-- Genesis 48:5 (Pym 76, 3963). -/
def v3_256 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.He, .Nun, .Vav, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Lamed, .Yod],
    [.He, .MemFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Kaf, .Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod]
  ]
theorem v3_256_pair : verseCount .Hebrew v3_256 = 76 ∧ verseTotal .Hebrew v3_256 = 3963 := ⟨rfl, rfl⟩

/-- Genesis 48:6 (Pym 47, 3148). -/
def v3_257 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Lamed, .Dalet, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Lamed, .Dalet, .Tav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .MemFinal]
  ]
theorem v3_257_pair : verseCount .Hebrew v3_257 = 47 ∧ verseTotal .Hebrew v3_257 = 3148 := ⟨rfl, rfl⟩

/-- Genesis 48:7 (Pym 77, 5535). -/
def v3_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Bet, .Bet, .Alef, .Yod],
    [.Mem, .Pe, .Dalet, .NunFinal],
    [.Mem, .Tav, .He],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Het, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Kaf, .Bet, .Resh, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Alef],
    [.Alef, .Pe, .Resh, .Tav, .He],
    [.Vav, .Alef, .Qof, .Bet, .Resh, .He],
    [.Shin, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Pe, .Resh, .Tav],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v3_258_pair : verseCount .Hebrew v3_258 = 77 ∧ verseTotal .Hebrew v3_258 = 5535 := ⟨rfl, rfl⟩

/-- Genesis 48:8 (Pym 28, 1720). -/
def v3_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Lamed, .He]
  ]
theorem v3_259_pair : verseCount .Hebrew v3_259 = 28 ∧ verseTotal .Hebrew v3_259 = 1720 := ⟨rfl, rfl⟩

/-- Genesis 48:9 (Pym 55, 2477). -/
def v3_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Het, .MemFinal],
    [.Nun, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .MemFinal]
  ]
theorem v3_260_pair : verseCount .Hebrew v3_260 = 55 ∧ verseTotal .Hebrew v3_260 = 2477 := ⟨rfl, rfl⟩

/-- Genesis 48:10 (Pym 55, 3149). -/
def v3_261 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Bet, .Dalet, .Vav],
    [.Mem, .Zayin, .Qof, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Qof],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Yod, .Het, .Bet, .Qof],
    [.Lamed, .He, .MemFinal]
  ]
theorem v3_261_pair : verseCount .Hebrew v3_261 = 55 ∧ verseTotal .Hebrew v3_261 = 3149 := ⟨rfl, rfl⟩

/-- Genesis 48:11 (Pym 54, 3447). -/
def v3_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Resh, .Alef, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Pe, .Lamed, .Lamed, .Tav, .Yod],
    [.Vav, .He, .Nun, .He],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal]
  ]
theorem v3_262_pair : verseCount .Hebrew v3_262 = 54 ∧ verseTotal .Hebrew v3_262 = 3447 := ⟨rfl, rfl⟩

/-- Genesis 48:12 (Pym 35, 2251). -/
def v3_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Bet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Alef, .Pe, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v3_263_pair : verseCount .Hebrew v3_263 = 35 ∧ verseTotal .Hebrew v3_263 = 2251 := ⟨rfl, rfl⟩

/-- Genesis 48:13 (Pym 69, 5126). -/
def v3_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Mem, .Shin, .Mem, .Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Bet, .Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v3_264_pair : verseCount .Hebrew v3_264 = 69 ∧ verseTotal .Hebrew v3_264 = 5126 := ⟨rfl, rfl⟩

/-- Genesis 48:14 (Pym 77, 6672). -/
def v3_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.He, .Tsadi, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Alef, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Mem, .Nun, .Shin, .He],
    [.Shin, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.He, .Bet, .Kaf, .Vav, .Resh]
  ]
theorem v3_265_pair : verseCount .Hebrew v3_265 = 77 ∧ verseTotal .Hebrew v3_265 = 6672 := ⟨rfl, rfl⟩

/-- Genesis 48:15 (Pym 77, 4225). -/
def v3_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Vav],
    [.Alef, .Bet, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Tav, .Yod],
    [.Mem, .Ayin, .Vav, .Dalet, .Yod],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v3_266_pair : verseCount .Hebrew v3_266 = 77 ∧ verseTotal .Hebrew v3_266 = 4225 := ⟨rfl, rfl⟩

/-- Genesis 48:16 (Pym 73, 4710). -/
def v3_267 : VerseOf .Hebrew := [
    [.He, .Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Gimel, .Alef, .Lamed],
    [.Alef, .Tav, .Yod],
    [.Mem, .Kaf, .Lamed],
    [.Resh, .Ayin],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .He, .MemFinal],
    [.Shin, .Mem, .Yod],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Dalet, .Gimel, .Vav],
    [.Lamed, .Resh, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v3_267_pair : verseCount .Hebrew v3_267 = 73 ∧ verseTotal .Hebrew v3_267 = 4710 := ⟨rfl, rfl⟩

/-- Genesis 48:17 (Pym 84, 5826). -/
def v3_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Yod, .Dalet],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Mem, .KafFinal],
    [.Yod, .Dalet],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .He, .Samekh, .Yod, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v3_268_pair : verseCount .Hebrew v3_268 = 84 ∧ verseTotal .Hebrew v3_268 = 5826 := ⟨rfl, rfl⟩

/-- Genesis 48:18 (Pym 44, 1933). -/
def v3_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Alef, .Bet, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .He],
    [.He, .Bet, .Kaf, .Resh],
    [.Shin, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav]
  ]
theorem v3_269_pair : verseCount .Hebrew v3_269 = 44 ∧ verseTotal .Hebrew v3_269 = 1933 := ⟨rfl, rfl⟩

/-- Genesis 48:19 (Pym 87, 2675). -/
def v3_270 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Alef, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Qof, .Tet, .NunFinal],
    [.Yod, .Gimel, .Dalet, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Lamed, .Alef],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v3_270_pair : verseCount .Hebrew v3_270 = 87 ∧ verseTotal .Hebrew v3_270 = 2675 := ⟨rfl, rfl⟩

/-- Genesis 48:20 (Pym 74, 4577). -/
def v3_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Vav, .Resh],
    [.Bet, .KafFinal],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Mem, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v3_271_pair : verseCount .Hebrew v3_271 = 74 ∧ verseTotal .Hebrew v3_271 = 4577 := ⟨rfl, rfl⟩

/-- Genesis 48:21 (Pym 58, 3427). -/
def v3_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_272_pair : verseCount .Hebrew v3_272 = 58 ∧ verseTotal .Hebrew v3_272 = 3427 := ⟨rfl, rfl⟩

/-- Genesis 48:22 (Pym 49, 3888). -/
def v3_273 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .Kaf, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Mem, .Yod, .Dalet],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Bet, .Het, .Resh, .Bet, .Yod],
    [.Vav, .Bet, .Qof, .Shin, .Tav, .Yod]
  ]
theorem v3_273_pair : verseCount .Hebrew v3_273 = 49 ∧ verseTotal .Hebrew v3_273 = 3888 := ⟨rfl, rfl⟩

/-- Genesis 49:1 (Pym 58, 3526). -/
def v3_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Alef, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_274_pair : verseCount .Hebrew v3_274 = 58 ∧ verseTotal .Hebrew v3_274 = 3526 := ⟨rfl, rfl⟩

/-- Genesis 49:2 (Pym 34, 1936). -/
def v3_275 : VerseOf .Hebrew := [
    [.He, .Qof, .Bet, .Tsadi, .Vav],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v3_275_pair : verseCount .Hebrew v3_275 = 34 ∧ verseTotal .Hebrew v3_275 = 1936 := ⟨rfl, rfl⟩

/-- Genesis 49:3 (Pym 37, 3923). -/
def v3_276 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Alef, .Tav, .He],
    [.Kaf, .Het, .Yod],
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Alef, .Vav, .Nun, .Yod],
    [.Yod, .Tav, .Resh],
    [.Shin, .Alef, .Tav],
    [.Vav, .Yod, .Tav, .Resh],
    [.Ayin, .Zayin]
  ]
theorem v3_276_pair : verseCount .Hebrew v3_276 = 37 ∧ verseTotal .Hebrew v3_276 = 3923 := ⟨rfl, rfl⟩

/-- Genesis 49:4 (Pym 42, 2954). -/
def v3_277 : VerseOf .Hebrew := [
    [.Pe, .Het, .Zayin],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .Tav, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Mem, .Shin, .Kaf, .Bet, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Zayin],
    [.Het, .Lamed, .Lamed, .Tav],
    [.Yod, .Tsadi, .Vav, .Ayin, .Yod],
    [.Ayin, .Lamed, .He]
  ]
theorem v3_277_pair : verseCount .Hebrew v3_277 = 42 ∧ verseTotal .Hebrew v3_277 = 2954 := ⟨rfl, rfl⟩

/-- Genesis 49:5 (Pym 26, 1460). -/
def v3_278 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Vav, .Yod],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Het, .Mem, .Samekh],
    [.Mem, .Kaf, .Resh, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v3_278_pair : verseCount .Hebrew v3_278 = 26 ∧ verseTotal .Hebrew v3_278 = 1460 := ⟨rfl, rfl⟩

/-- Genesis 49:6 (Pym 53, 3584). -/
def v3_279 : VerseOf .Hebrew := [
    [.Bet, .Samekh, .Dalet, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Qof, .He, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Dalet],
    [.Kaf, .Bet, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Pe, .MemFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Resh, .Tsadi, .Nun, .MemFinal],
    [.Ayin, .Qof, .Resh, .Vav],
    [.Shin, .Vav, .Resh]
  ]
theorem v3_279_pair : verseCount .Hebrew v3_279 = 53 ∧ verseTotal .Hebrew v3_279 = 3584 := ⟨rfl, rfl⟩

/-- Genesis 49:7 (Pym 45, 3321). -/
def v3_280 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Pe, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Zayin],
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Shin, .Tav, .He],
    [.Alef, .Het, .Lamed, .Qof, .MemFinal],
    [.Bet, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Pe, .Yod, .Tsadi, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_280_pair : verseCount .Hebrew v3_280 = 45 ∧ verseTotal .Hebrew v3_280 = 3321 := ⟨rfl, rfl⟩

/-- Genesis 49:8 (Pym 44, 1825). -/
def v3_281 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Dalet, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Ayin, .Resh, .PeFinal],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v3_281_pair : verseCount .Hebrew v3_281 = 44 ∧ verseTotal .Hebrew v3_281 = 1825 := ⟨rfl, rfl⟩

/-- Genesis 49:9 (Pym 48, 2509). -/
def v3_282 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Resh],
    [.Alef, .Resh, .Yod, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Tet, .Resh, .PeFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Tav],
    [.Kaf, .Resh, .Ayin],
    [.Resh, .Bet, .TsadiFinal],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Vav, .Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Mem, .Yod],
    [.Yod, .Qof, .Yod, .Mem, .Nun, .Vav]
  ]
theorem v3_282_pair : verseCount .Hebrew v3_282 = 48 ∧ verseTotal .Hebrew v3_282 = 2509 := ⟨rfl, rfl⟩

/-- Genesis 49:10 (Pym 51, 2472). -/
def v3_283 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Shin, .Bet, .Tet],
    [.Mem, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Het, .Qof, .Qof],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Shin, .Yod, .Lamed, .He],
    [.Vav, .Lamed, .Vav],
    [.Yod, .Qof, .He, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v3_283_pair : verseCount .Hebrew v3_283 = 51 ∧ verseTotal .Hebrew v3_283 = 2472 := ⟨rfl, rfl⟩

/-- Genesis 49:11 (Pym 49, 3066). -/
def v3_284 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Resh, .Yod],
    [.Lamed, .Gimel, .Pe, .NunFinal],
    [.Ayin, .Yod, .Resh, .He],
    [.Vav, .Lamed, .Shin, .Resh, .Qof, .He],
    [.Bet, .Nun, .Yod],
    [.Alef, .Tav, .Nun, .Vav],
    [.Kaf, .Bet, .Samekh],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Lamed, .Bet, .Shin, .Vav],
    [.Vav, .Bet, .Dalet, .MemFinal],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .Tav, .He]
  ]
theorem v3_284_pair : verseCount .Hebrew v3_284 = 49 ∧ verseTotal .Hebrew v3_284 = 3066 := ⟨rfl, rfl⟩

/-- Genesis 49:12 (Pym 27, 966). -/
def v3_285 : VerseOf .Hebrew := [
    [.Het, .Kaf, .Lamed, .Yod, .Lamed, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Mem, .Yod, .Yod, .NunFinal],
    [.Vav, .Lamed, .Bet, .NunFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Mem, .Het, .Lamed, .Bet]
  ]
theorem v3_285_pair : verseCount .Hebrew v3_285 = 27 ∧ verseTotal .Hebrew v3_285 = 966 := ⟨rfl, rfl⟩

/-- Genesis 49:13 (Pym 42, 2204). -/
def v3_286 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Lamed, .Het, .Vav, .PeFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Het, .Vav, .PeFinal],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Yod, .Resh, .Kaf, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Tsadi, .Yod, .Dalet, .NunFinal]
  ]
theorem v3_286_pair : verseCount .Hebrew v3_286 = 42 ∧ verseTotal .Hebrew v3_286 = 2204 := ⟨rfl, rfl⟩

/-- Genesis 49:14 (Pym 24, 2550). -/
def v3_287 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Het, .Mem, .Resh],
    [.Gimel, .Resh, .MemFinal],
    [.Resh, .Bet, .TsadiFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Mem, .Shin, .Pe, .Tav, .Yod, .MemFinal]
  ]
theorem v3_287_pair : verseCount .Hebrew v3_287 = 24 ∧ verseTotal .Hebrew v3_287 = 2550 := ⟨rfl, rfl⟩

/-- Genesis 49:15 (Pym 47, 2015). -/
def v3_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Nun, .Het, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Nun, .Ayin, .Mem, .He],
    [.Vav, .Yod, .Tet],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Lamed, .Samekh, .Bet, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Mem, .Samekh],
    [.Ayin, .Bet, .Dalet]
  ]
theorem v3_288_pair : verseCount .Hebrew v3_288 = 47 ∧ verseTotal .Hebrew v3_288 = 2015 := ⟨rfl, rfl⟩

/-- Genesis 49:16 (Pym 22, 1139). -/
def v3_289 : VerseOf .Hebrew := [
    [.Dalet, .NunFinal],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Alef, .Het, .Dalet],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_289_pair : verseCount .Hebrew v3_289 = 22 ∧ verseTotal .Hebrew v3_289 = 1139 := ⟨rfl, rfl⟩

/-- Genesis 49:17 (Pym 48, 2862). -/
def v3_290 : VerseOf .Hebrew := [
    [.Yod, .He, .Yod],
    [.Dalet, .NunFinal],
    [.Nun, .Het, .Shin],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Pe, .Yod, .Pe, .NunFinal],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Resh, .Het],
    [.He, .Nun, .Shin, .KafFinal],
    [.Ayin, .Qof, .Bet, .Yod],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Alef, .Het, .Vav, .Resh]
  ]
theorem v3_290_pair : verseCount .Hebrew v3_290 = 48 ∧ verseTotal .Hebrew v3_290 = 2862 := ⟨rfl, rfl⟩

/-- Genesis 49:18 (Pym 16, 1388). -/
def v3_291 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .Tav, .KafFinal],
    [.Qof, .Vav, .Yod, .Tav, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v3_291_pair : verseCount .Hebrew v3_291 = 16 ∧ verseTotal .Hebrew v3_291 = 1388 := ⟨rfl, rfl⟩

/-- Genesis 49:19 (Pym 22, 310). -/
def v3_292 : VerseOf .Hebrew := [
    [.Gimel, .Dalet],
    [.Gimel, .Dalet, .Vav, .Dalet],
    [.Yod, .Gimel, .Vav, .Dalet, .Nun, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Gimel, .Dalet],
    [.Ayin, .Qof, .Bet]
  ]
theorem v3_292_pair : verseCount .Hebrew v3_292 = 22 ∧ verseTotal .Hebrew v3_292 = 310 := ⟨rfl, rfl⟩

/-- Genesis 49:20 (Pym 27, 1762). -/
def v3_293 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Nun, .He],
    [.Lamed, .Het, .Mem, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Ayin, .Dalet, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal]
  ]
theorem v3_293_pair : verseCount .Hebrew v3_293 = 27 ∧ verseTotal .Hebrew v3_293 = 1762 := ⟨rfl, rfl⟩

/-- Genesis 49:21 (Pym 24, 2295). -/
def v3_294 : VerseOf .Hebrew := [
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Yod, .Lamed, .He],
    [.Shin, .Lamed, .Het, .He],
    [.He, .Nun, .Tav, .NunFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Shin, .Pe, .Resh]
  ]
theorem v3_294_pair : verseCount .Hebrew v3_294 = 24 ∧ verseTotal .Hebrew v3_294 = 2295 := ⟨rfl, rfl⟩

/-- Genesis 49:22 (Pym 34, 3103). -/
def v3_295 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Pe, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Nun, .Vav, .Tav],
    [.Tsadi, .Ayin, .Dalet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Vav, .Resh]
  ]
theorem v3_295_pair : verseCount .Hebrew v3_295 = 34 ∧ verseTotal .Hebrew v3_295 = 3103 := ⟨rfl, rfl⟩

/-- Genesis 49:23 (Pym 26, 1317). -/
def v3_296 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Resh, .He, .Vav],
    [.Vav, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Shin, .Tet, .Mem, .He, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod],
    [.Het, .Tsadi, .Yod, .MemFinal]
  ]
theorem v3_296_pair : verseCount .Hebrew v3_296 = 26 ∧ verseTotal .Hebrew v3_296 = 1317 := ⟨rfl, rfl⟩

/-- Genesis 49:24 (Pym 52, 4111). -/
def v3_297 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet],
    [.Bet, .Alef, .Yod, .Tav, .NunFinal],
    [.Qof, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Pe, .Zayin, .Vav],
    [.Zayin, .Resh, .Ayin, .Yod],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Shin, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Alef, .Bet, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_297_pair : verseCount .Hebrew v3_297 = 52 ∧ verseTotal .Hebrew v3_297 = 4111 := ⟨rfl, rfl⟩

/-- Genesis 49:25 (Pym 63, 6351). -/
def v3_298 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .Tsadi, .Tav],
    [.Tav, .Het, .Tav],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .MemFinal]
  ]
theorem v3_298_pair : verseCount .Hebrew v3_298 = 63 ∧ verseTotal .Hebrew v3_298 = 6351 := ⟨rfl, rfl⟩

/-- Genesis 49:26 (Pym 63, 5009). -/
def v3_299 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Kaf, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Gimel, .Bet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Tav],
    [.He, .Vav, .Resh, .Yod],
    [.Ayin, .Dalet],
    [.Tav, .Alef, .Vav, .Tav],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Qof, .Dalet],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v3_299_pair : verseCount .Hebrew v3_299 = 63 ∧ verseTotal .Hebrew v3_299 = 5009 := ⟨rfl, rfl⟩

/-- Genesis 49:27 (Pym 35, 1726). -/
def v3_300 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .Mem, .Yod, .NunFinal],
    [.Zayin, .Alef, .Bet],
    [.Yod, .Tet, .Resh, .PeFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Ayin, .Dalet],
    [.Vav, .Lamed, .Ayin, .Resh, .Bet],
    [.Yod, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed]
  ]
theorem v3_300_pair : verseCount .Hebrew v3_300 = 35 ∧ verseTotal .Hebrew v3_300 = 1726 := ⟨rfl, rfl⟩

/-- Genesis 49:28 (Pym 66, 5980). -/
def v3_301 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Vav, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Bet, .Resh, .Kaf, .Tav, .Vav],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v3_301_pair : verseCount .Hebrew v3_301 = 66 ∧ verseTotal .Hebrew v3_301 = 5980 := ⟨rfl, rfl⟩

/-- Genesis 49:29 (Pym 65, 4450). -/
def v3_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.He, .Het, .Tav, .Yod]
  ]
theorem v3_302_pair : verseCount .Hebrew v3_302 = 65 ∧ verseTotal .Hebrew v3_302 = 4450 := ⟨rfl, rfl⟩

/-- Genesis 49:30 (Pym 74, 6445). -/
def v3_303 : VerseOf .Hebrew := [
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.He, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .He],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Mem, .Alef, .Tav],
    [.Ayin, .Pe, .Resh, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Lamed, .Alef, .Het, .Zayin, .Tav],
    [.Qof, .Bet, .Resh]
  ]
theorem v3_303_pair : verseCount .Hebrew v3_303 = 74 ∧ verseTotal .Hebrew v3_303 = 6445 := ⟨rfl, rfl⟩

/-- Genesis 49:31 (Pym 62, 7104). -/
def v3_304 : VerseOf .Hebrew := [
    [.Shin, .Mem, .He],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Shin, .Mem, .He],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Shin, .Mem, .He],
    [.Qof, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Alef, .He]
  ]
theorem v3_304_pair : verseCount .Hebrew v3_304 = 62 ∧ verseTotal .Hebrew v3_304 = 7104 := ⟨rfl, rfl⟩

/-- Genesis 49:32 (Pym 27, 2255). -/
def v3_305 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Nun, .He],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav]
  ]
theorem v3_305_pair : verseCount .Hebrew v3_305 = 27 ∧ verseTotal .Hebrew v3_305 = 2255 := ⟨rfl, rfl⟩

/-- Genesis 49:33 (Pym 50, 2148). -/
def v3_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Tsadi, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Tet, .He],
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav]
  ]
theorem v3_306_pair : verseCount .Hebrew v3_306 = 50 ∧ verseTotal .Hebrew v3_306 = 2148 := ⟨rfl, rfl⟩

/-- Genesis 50:1 (Pym 31, 1147). -/
def v3_307 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Qof],
    [.Lamed, .Vav]
  ]
theorem v3_307_pair : verseCount .Hebrew v3_307 = 31 ∧ verseTotal .Hebrew v3_307 = 1147 := ⟨rfl, rfl⟩

/-- Genesis 50:2 (Pym 52, 3382). -/
def v3_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Lamed, .Het, .Nun, .Tet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Tet, .Vav],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v3_308_pair : verseCount .Hebrew v3_308 = 52 ∧ verseTotal .Hebrew v3_308 = 3382 := ⟨rfl, rfl⟩

/-- Genesis 50:3 (Pym 56, 2186). -/
def v3_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.He, .Het, .Nun, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v3_309_pair : verseCount .Hebrew v3_309 = 56 ∧ verseTotal .Hebrew v3_309 = 2186 := ⟨rfl, rfl⟩

/-- Genesis 50:4 (Pym 73, 4091). -/
def v3_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Yod, .Mem, .Yod],
    [.Bet, .Kaf, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Nun, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_310_pair : verseCount .Hebrew v3_310 = 73 ∧ verseTotal .Hebrew v3_310 = 4091 := ⟨rfl, rfl⟩

/-- Genesis 50:5 (Pym 82, 6083). -/
def v3_311 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Yod],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav],
    [.Bet, .Qof, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Yod, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Shin, .Mem, .He],
    [.Tav, .Qof, .Bet, .Resh, .Nun, .Yod],
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Ayin, .Lamed, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Qof, .Bet, .Resh, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He]
  ]
theorem v3_311_pair : verseCount .Hebrew v3_311 = 82 ∧ verseTotal .Hebrew v3_311 = 6083 := ⟨rfl, rfl⟩

/-- Genesis 50:6 (Pym 32, 2387). -/
def v3_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Ayin, .Lamed, .He],
    [.Vav, .Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Shin, .Bet, .Yod, .Ayin, .KafFinal]
  ]
theorem v3_312_pair : verseCount .Hebrew v3_312 = 32 ∧ verseTotal .Hebrew v3_312 = 2387 := ⟨rfl, rfl⟩

/-- Genesis 50:7 (Pym 59, 3523). -/
def v3_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_313_pair : verseCount .Hebrew v3_313 = 59 ∧ verseTotal .Hebrew v3_313 = 3523 := ⟨rfl, rfl⟩

/-- Genesis 50:8 (Pym 49, 2787). -/
def v3_314 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Resh, .Qof],
    [.Tet, .Pe, .MemFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .MemFinal],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal]
  ]
theorem v3_314_pair : verseCount .Hebrew v3_314 = 49 ∧ verseTotal .Hebrew v3_314 = 2787 := ⟨rfl, rfl⟩

/-- Genesis 50:9 (Pym 34, 1380). -/
def v3_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Gimel, .MemFinal],
    [.Resh, .Kaf, .Bet],
    [.Gimel, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v3_315_pair : verseCount .Hebrew v3_315 = 34 ∧ verseTotal .Hebrew v3_315 = 1380 := ⟨rfl, rfl⟩

/-- Genesis 50:10 (Pym 69, 3565). -/
def v3_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Gimel, .Resh, .NunFinal],
    [.He, .Alef, .Tet, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Alef, .Bet, .Lamed],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v3_316_pair : verseCount .Hebrew v3_316 = 69 ∧ verseTotal .Hebrew v3_316 = 3565 := ⟨rfl, rfl⟩

/-- Genesis 50:11 (Pym 82, 4766). -/
def v3_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Lamed],
    [.Bet, .Gimel, .Resh, .NunFinal],
    [.He, .Alef, .Tet, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Bet, .Lamed],
    [.Kaf, .Bet, .Dalet],
    [.Zayin, .He],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v3_317_pair : verseCount .Hebrew v3_317 = 82 ∧ verseTotal .Hebrew v3_317 = 4766 := ⟨rfl, rfl⟩

/-- Genesis 50:12 (Pym 20, 1223). -/
def v3_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .MemFinal]
  ]
theorem v3_318_pair : verseCount .Hebrew v3_318 = 20 ∧ verseTotal .Hebrew v3_318 = 1223 := ⟨rfl, rfl⟩

/-- Genesis 50:13 (Pym 88, 7368). -/
def v3_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Ayin, .Resh, .Tav],
    [.Shin, .Dalet, .He],
    [.He, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .He],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Alef, .Het, .Zayin, .Tav],
    [.Qof, .Bet, .Resh],
    [.Mem, .Alef, .Tav],
    [.Ayin, .Pe, .Resh, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef]
  ]
theorem v3_319_pair : verseCount .Hebrew v3_319 = 88 ∧ verseTotal .Hebrew v3_319 = 7368 := ⟨rfl, rfl⟩

/-- Genesis 50:14 (Pym 57, 3219). -/
def v3_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v3_320_pair : verseCount .Hebrew v3_320 = 57 ∧ verseTotal .Hebrew v3_320 = 3219 := ⟨rfl, rfl⟩

/-- Genesis 50:15 (Pym 69, 4285). -/
def v3_321 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Mem, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Yod, .Shin, .Tet, .Mem, .Nun, .Vav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .He, .Shin, .Bet],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Mem, .Lamed, .Nun, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v3_321_pair : verseCount .Hebrew v3_321 = 69 ∧ verseTotal .Hebrew v3_321 = 4285 := ⟨rfl, rfl⟩

/-- Genesis 50:16 (Pym 34, 1603). -/
def v3_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Vav, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v3_322_pair : verseCount .Hebrew v3_322 = 34 ∧ verseTotal .Hebrew v3_322 = 1603 := ⟨rfl, rfl⟩

/-- Genesis 50:17 (Pym 83, 4586). -/
def v3_323 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Nun, .Alef],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Pe, .Shin, .Ayin],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Gimel, .Mem, .Lamed, .Vav, .KafFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Lamed, .Pe, .Shin, .Ayin],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Yod, .Bet, .KafFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Dalet, .Bet, .Resh, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav]
  ]
theorem v3_323_pair : verseCount .Hebrew v3_323 = 83 ∧ verseTotal .Hebrew v3_323 = 4586 := ⟨rfl, rfl⟩

/-- Genesis 50:18 (Pym 39, 1028). -/
def v3_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Gimel, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Nun, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v3_324_pair : verseCount .Hebrew v3_324 = 39 ∧ verseTotal .Hebrew v3_324 = 1028 := ⟨rfl, rfl⟩

/-- Genesis 50:19 (Pym 34, 2127). -/
def v3_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.He, .Tav, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v3_325_pair : verseCount .Hebrew v3_325 = 34 ∧ verseTotal .Hebrew v3_325 = 2127 := ⟨rfl, rfl⟩

/-- Genesis 50:20 (Pym 51, 3452). -/
def v3_326 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Het, .Shin, .Bet, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Ayin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Shin, .Bet, .He],
    [.Lamed, .Tet, .Bet, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Het, .Yod, .Tav],
    [.Ayin, .MemFinal],
    [.Resh, .Bet]
  ]
theorem v3_326_pair : verseCount .Hebrew v3_326 = 51 ∧ verseTotal .Hebrew v3_326 = 3452 := ⟨rfl, rfl⟩

/-- Genesis 50:21 (Pym 50, 3283). -/
def v3_327 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Kaf, .Lamed, .Kaf, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tet, .Pe, .Kaf, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .MemFinal]
  ]
theorem v3_327_pair : verseCount .Hebrew v3_327 = 50 ∧ verseTotal .Hebrew v3_327 = 3283 := ⟨rfl, rfl⟩

/-- Genesis 50:22 (Pym 44, 2517). -/
def v3_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v3_328_pair : verseCount .Hebrew v3_328 = 44 ∧ verseTotal .Hebrew v3_328 = 2517 := ⟨rfl, rfl⟩

/-- Genesis 50:23 (Pym 51, 2836). -/
def v3_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Yod, .Lamed, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Kaf, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v3_329_pair : verseCount .Hebrew v3_329 = 51 ∧ verseTotal .Hebrew v3_329 = 2836 := ⟨rfl, rfl⟩

/-- Genesis 50:24 (Pym 87, 5281). -/
def v3_330 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tav],
    [.Vav, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .Qof, .Dalet],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v3_330_pair : verseCount .Hebrew v3_330 = 87 ∧ verseTotal .Hebrew v3_330 = 5281 := ⟨rfl, rfl⟩

/-- Genesis 50:25 (Pym 55, 4358). -/
def v3_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod],
    [.Mem, .Zayin, .He]
  ]
theorem v3_331_pair : verseCount .Hebrew v3_331 = 55 ∧ verseTotal .Hebrew v3_331 = 4358 := ⟨rfl, rfl⟩

/-- Genesis 50:26 (Pym 46, 3189). -/
def v3_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Tet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Yod, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v3_332_pair : verseCount .Hebrew v3_332 = 46 ∧ verseTotal .Hebrew v3_332 = 3189 := ⟨rfl, rfl⟩
