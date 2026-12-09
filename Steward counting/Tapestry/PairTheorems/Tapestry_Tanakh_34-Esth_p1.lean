/-!
# The Tapestry — Tanakh 34-Esth, part 1 of 1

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


/-- Esther 1:1 (Pym 57, 3462). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.He, .Vav, .Alef],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He, .Dalet, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Vav, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Dalet, .Yod, .Nun, .He]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 57 ∧ verseTotal .Hebrew v0_0 = 3462 := ⟨rfl, rfl⟩

/-- Esther 1:2 (Pym 47, 3854). -/
def v0_1 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Kaf, .Shin, .Bet, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 47 ∧ verseTotal .Hebrew v0_1 = 3854 := ⟨rfl, rfl⟩

/-- Esther 1:3 (Pym 66, 5758). -/
def v0_2 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Lamed, .Vav, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Het, .Yod, .Lamed],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Mem, .Dalet, .Yod],
    [.He, .Pe, .Resh, .Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 66 ∧ verseTotal .Hebrew v0_2 = 5758 := ⟨rfl, rfl⟩

/-- Esther 1:4 (Pym 59, 5667). -/
def v0_3 : VerseOf .Hebrew := [
    [.Bet, .He, .Resh, .Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Resh],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Qof, .Resh],
    [.Tav, .Pe, .Alef, .Resh, .Tav],
    [.Gimel, .Dalet, .Vav, .Lamed, .Tav, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 59 ∧ verseTotal .Hebrew v0_3 = 5667 := ⟨rfl, rfl⟩

/-- Esther 1:5 (Pym 85, 5691). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Lamed, .Vav, .Alef, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Lamed, .Mem, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tet, .NunFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Gimel, .Nun, .Tav],
    [.Bet, .Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 85 ∧ verseTotal .Hebrew v0_4 = 5691 := ⟨rfl, rfl⟩

/-- Esther 1:6 (Pym 79, 5992). -/
def v0_5 : VerseOf .Hebrew := [
    [.Het, .Vav, .Resh],
    [.Kaf, .Resh, .Pe, .Samekh],
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Alef, .Het, .Vav, .Zayin],
    [.Bet, .Het, .Bet, .Lamed, .Yod],
    [.Bet, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Shin],
    [.Mem, .Tet, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Ayin, .Lamed],
    [.Resh, .Tsadi, .Pe, .Tav],
    [.Bet, .He, .Tet],
    [.Vav, .Shin, .Shin],
    [.Vav, .Dalet, .Resh],
    [.Vav, .Samekh, .Het, .Resh, .Tav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 79 ∧ verseTotal .Hebrew v0_5 = 5992 := ⟨rfl, rfl⟩

/-- Esther 1:7 (Pym 46, 2448). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Qof, .Vav, .Tav],
    [.Bet, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Shin, .Vav, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Resh, .Bet],
    [.Kaf, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 46 ∧ verseTotal .Hebrew v0_6 = 2448 := ⟨rfl, rfl⟩

/-- Esther 1:8 (Pym 53, 4161). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Tav, .Yod, .He],
    [.Kaf, .Dalet, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Nun, .Samekh],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Samekh, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Bet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Yod, .Shin]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 53 ∧ verseTotal .Hebrew v0_7 = 4161 := ⟨rfl, rfl⟩

/-- Esther 1:9 (Pym 46, 5134). -/
def v0_8 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Shin, .Tav, .He],
    [.Mem, .Shin, .Tav, .He],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 46 ∧ verseTotal .Hebrew v0_8 = 5134 := ⟨rfl, rfl⟩

/-- Esther 1:10 (Pym 95, 7121). -/
def v0_9 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Lamed, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He, .Vav, .Mem, .NunFinal],
    [.Bet, .Zayin, .Tav, .Alef],
    [.Het, .Resh, .Bet, .Vav, .Nun, .Alef],
    [.Bet, .Gimel, .Tav, .Alef],
    [.Vav, .Alef, .Bet, .Gimel, .Tav, .Alef],
    [.Zayin, .Tav, .Resh],
    [.Vav, .Kaf, .Resh, .Kaf, .Samekh],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.He, .Mem, .Shin, .Resh, .Tav, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 95 ∧ verseTotal .Hebrew v0_9 = 7121 := ⟨rfl, rfl⟩

/-- Esther 1:11 (Pym 69, 5231). -/
def v0_10 : VerseOf .Hebrew := [
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Tav, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Pe, .Yod, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.He, .Yod, .Alef]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 69 ∧ verseTotal .Hebrew v0_10 = 5231 := ⟨rfl, rfl⟩

/-- Esther 1:12 (Pym 62, 3728). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Alef, .NunFinal],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Shin, .Tav, .Yod],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Het, .Mem, .Tav, .Vav],
    [.Bet, .Ayin, .Resh, .He],
    [.Bet, .Vav]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 62 ∧ verseTotal .Hebrew v0_11 = 3728 := ⟨rfl, rfl⟩

/-- Esther 1:13 (Pym 51, 2308). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.He, .Ayin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Dalet, .Tav],
    [.Vav, .Dalet, .Yod, .NunFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 51 ∧ verseTotal .Hebrew v0_12 = 2308 := ⟨rfl, rfl⟩

/-- Esther 1:14 (Pym 81, 7843). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Resh, .Shin, .Nun, .Alef],
    [.Shin, .Tav, .Resh],
    [.Alef, .Dalet, .Mem, .Tav, .Alef],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Mem, .Resh, .Samekh],
    [.Mem, .Resh, .Samekh, .Nun, .Alef],
    [.Mem, .Mem, .Vav, .Kaf, .NunFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Shin, .Resh, .Yod],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Resh, .Alef, .Yod],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Nun, .He],
    [.Bet, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 81 ∧ verseTotal .Hebrew v0_13 = 7843 := ⟨rfl, rfl⟩

/-- Esther 1:15 (Pym 57, 5494). -/
def v0_14 : VerseOf .Hebrew := [
    [.Kaf, .Dalet, .Tav],
    [.Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Tav, .He],
    [.Alef, .Tav],
    [.Mem, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Bet, .Yod, .Dalet],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 57 ∧ verseTotal .Hebrew v0_14 = 5494 := ⟨rfl, rfl⟩

/-- Esther 1:16 (Pym 93, 5839). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Vav, .Mem, .Kaf, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Ayin, .Vav, .Tav, .He],
    [.Vav, .Shin, .Tav, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 93 ∧ verseTotal .Hebrew v0_15 = 5839 := ⟨rfl, rfl⟩

/-- Esther 1:17 (Pym 87, 4732). -/
def v0_16 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .He, .Bet, .Zayin, .Vav, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .He, .NunFinal],
    [.Bet, .Alef, .Mem, .Resh, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Alef, .Mem, .Resh],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Alef, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 87 ∧ verseTotal .Hebrew v0_16 = 4732 := ⟨rfl, rfl⟩

/-- Esther 1:18 (Pym 65, 4786). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Tav, .Alef, .Mem, .Resh, .Nun, .He],
    [.Shin, .Resh, .Vav, .Tav],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Dalet, .Yod],
    [.Bet, .Zayin, .Yod, .Vav, .NunFinal],
    [.Vav, .Qof, .Tsadi, .PeFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 65 ∧ verseTotal .Hebrew v0_17 = 4786 := ⟨rfl, rfl⟩

/-- Esther 1:19 (Pym 109, 7529). -/
def v0_18 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Tsadi, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Dalet, .Tav, .Yod],
    [.Pe, .Resh, .Samekh],
    [.Vav, .Mem, .Dalet, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Shin, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Vav, .Mem, .Lamed, .Kaf, .Vav, .Tav, .He],
    [.Yod, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Resh, .Ayin, .Vav, .Tav, .He],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Mem, .Mem, .Nun, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 109 ∧ verseTotal .Hebrew v0_18 = 7529 := ⟨rfl, rfl⟩

/-- Esther 1:20 (Pym 71, 4563). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Ayin],
    [.Pe, .Tav, .Gimel, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Bet, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Yod, .Qof, .Resh],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Lamed, .Mem, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tet, .NunFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 71 ∧ verseTotal .Hebrew v0_19 = 4563 := ⟨rfl, rfl⟩

/-- Esther 1:21 (Pym 41, 1909). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Mem, .Vav, .Kaf, .NunFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 41 ∧ verseTotal .Hebrew v0_20 = 1909 := ⟨rfl, rfl⟩

/-- Esther 1:22 (Pym 87, 5513). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Kaf, .Kaf, .Tav, .Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Kaf, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Shin, .Resh, .Resh],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Lamed, .Shin, .Vav, .NunFinal],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 87 ∧ verseTotal .Hebrew v0_21 = 5513 := ⟨rfl, rfl⟩

/-- Esther 2:1 (Pym 63, 6525). -/
def v0_22 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Shin, .KafFinal],
    [.Het, .Mem, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Gimel, .Zayin, .Resh],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 63 ∧ verseTotal .Hebrew v0_22 = 6525 := ⟨rfl, rfl⟩

/-- Esther 2:2 (Pym 49, 4421). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Yod, .Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Nun, .Ayin, .Resh, .Vav, .Tav],
    [.Bet, .Tav, .Vav, .Lamed, .Vav, .Tav],
    [.Tet, .Vav, .Bet, .Vav, .Tav],
    [.Mem, .Resh, .Alef, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 49 ∧ verseTotal .Hebrew v0_23 = 4421 := ⟨rfl, rfl⟩

/-- Esther 2:3 (Pym 114, 8203). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Pe, .Qof, .Yod, .Dalet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Vav, .Yod, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Ayin, .Resh, .He],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Tet, .Vav, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Alef, .Lamed],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.He, .Gimel, .Alef],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Vav, .NunFinal],
    [.Tav, .Mem, .Resh, .Vav, .Qof, .Yod, .He, .NunFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 114 ∧ verseTotal .Hebrew v0_24 = 8203 := ⟨rfl, rfl⟩

/-- Esther 2:4 (Pym 57, 4450). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Yod, .Tet, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Mem, .Lamed, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 57 ∧ verseTotal .Hebrew v0_25 = 4450 := ⟨rfl, rfl⟩

/-- Esther 2:5 (Pym 55, 3510). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.He, .Yod, .He],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Vav, .Shin, .Mem, .Vav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod],
    [.Bet, .NunFinal],
    [.Qof, .Yod, .Shin],
    [.Alef, .Yod, .Shin],
    [.Yod, .Mem, .Yod, .Nun, .Yod]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 55 ∧ verseTotal .Hebrew v0_26 = 3510 := ⟨rfl, rfl⟩

/-- Esther 2:6 (Pym 66, 3693). -/
def v0_27 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.He, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .Tav, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Kaf, .Nun, .Yod, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Nun, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 66 ∧ verseTotal .Hebrew v0_27 = 3693 := ⟨rfl, rfl⟩

/-- Esther 2:7 (Pym 85, 5371). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Samekh, .He],
    [.He, .Yod, .Alef],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Bet, .Tav],
    [.Dalet, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He],
    [.Alef, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Vav, .He, .Nun, .Ayin, .Resh, .He],
    [.Yod, .Pe, .Tav],
    [.Tav, .Alef, .Resh],
    [.Vav, .Tet, .Vav, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Vav, .Bet, .Mem, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Mem, .He],
    [.Lamed, .Qof, .Het, .He],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .Tav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 85 ∧ verseTotal .Hebrew v0_28 = 5371 := ⟨rfl, rfl⟩

/-- Esther 2:8 (Pym 86, 6427). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Tav, .Vav],
    [.Vav, .Bet, .He, .Qof, .Bet, .TsadiFinal],
    [.Nun, .Ayin, .Resh, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.He, .Gimel, .Yod],
    [.Vav, .Tav, .Lamed, .Qof, .Het],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.He, .Gimel, .Yod],
    [.Shin, .Mem, .Resh],
    [.He, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 86 ∧ verseTotal .Hebrew v0_29 = 6427 := ⟨rfl, rfl⟩

/-- Esther 2:9 (Pym 113, 10775). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Yod, .Tet, .Bet],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Shin, .Alef],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .He, .Lamed],
    [.Alef, .Tav],
    [.Tav, .Mem, .Resh, .Vav, .Qof, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Vav, .Tav, .He],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.He, .Nun, .Ayin, .Resh, .Vav, .Tav],
    [.He, .Resh, .Alef, .Yod, .Vav, .Tav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Vav, .Tav, .Yod, .He],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 113 ∧ verseTotal .Hebrew v0_30 = 10775 := ⟨rfl, rfl⟩

/-- Esther 2:10 (Pym 48, 3596). -/
def v0_31 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .He],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Tsadi, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 48 ∧ verseTotal .Hebrew v0_31 = 3596 := ⟨rfl, rfl⟩

/-- Esther 2:11 (Pym 59, 4615). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 59 ∧ verseTotal .Hebrew v0_32 = 4615 := ⟨rfl, rfl⟩

/-- Esther 2:12 (Pym 123, 9933). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Gimel, .Yod, .Ayin],
    [.Tav, .Resh],
    [.Nun, .Ayin, .Resh, .He],
    [.Vav, .Nun, .Ayin, .Resh, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Mem, .Qof, .TsadiFinal],
    [.He, .Yod, .Vav, .Tav],
    [.Lamed, .He],
    [.Kaf, .Dalet, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod],
    [.Mem, .Resh, .Vav, .Qof, .Yod, .He, .NunFinal],
    [.Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Resh],
    [.Vav, .Shin, .Shin, .He],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Bet, .Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Tav, .Mem, .Resh, .Vav, .Qof, .Yod],
    [.He, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 123 ∧ verseTotal .Hebrew v0_33 = 9933 := ⟨rfl, rfl⟩

/-- Esther 2:13 (Pym 60, 4214). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Zayin, .He],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Mem, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 60 ∧ verseTotal .Hebrew v0_34 = 4214 := ⟨rfl, rfl⟩

/-- Esther 2:14 (Pym 99, 6008). -/
def v0_35 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Resh, .Bet],
    [.He, .Yod, .Alef],
    [.Bet, .Alef, .He],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.He, .Yod, .Alef],
    [.Shin, .Bet, .He],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Dalet],
    [.Shin, .Ayin, .Shin, .Gimel, .Zayin],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Nun, .Qof, .Resh, .Alef, .He],
    [.Bet, .Shin, .MemFinal]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 99 ∧ verseTotal .Hebrew v0_35 = 6008 := ⟨rfl, rfl⟩

/-- Esther 2:15 (Pym 114, 8929). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Gimel, .Yod, .Ayin],
    [.Tav, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Het, .Yod, .Lamed],
    [.Dalet, .Dalet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het],
    [.Lamed, .Vav],
    [.Lamed, .Bet, .Tav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Qof, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Yod],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Nun, .Shin, .Alef, .Tav],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Yod, .He]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 114 ∧ verseTotal .Hebrew v0_36 = 8929 := ⟨rfl, rfl⟩

/-- Esther 2:16 (Pym 66, 6397). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Qof, .Het],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Yod, .Resh, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Tet, .Bet, .Tav],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 66 ∧ verseTotal .Hebrew v0_37 = 6397 := ⟨rfl, rfl⟩

/-- Esther 2:17 (Pym 78, 7253). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Alef],
    [.Het, .NunFinal],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Kaf, .Tav, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin, .He],
    [.Vav, .Yod, .Mem, .Lamed, .Yod, .Kaf, .He],
    [.Tav, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 78 ∧ verseTotal .Hebrew v0_38 = 7253 := ⟨rfl, rfl⟩

/-- Esther 2:18 (Pym 69, 6095). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .Vav],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Tav, .He],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .He, .Nun, .Het, .He],
    [.Lamed, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .Alef, .Tav],
    [.Kaf, .Yod, .Dalet],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 69 ∧ verseTotal .Hebrew v0_39 = 6095 := ⟨rfl, rfl⟩

/-- Esther 2:19 (Pym 33, 3068). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Qof, .Bet, .TsadiFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Vav, .Tav],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 33 ∧ verseTotal .Hebrew v0_40 = 3068 := ⟨rfl, rfl⟩

/-- Esther 2:20 (Pym 74, 6631). -/
def v0_41 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Mem, .Gimel, .Dalet, .Tav],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Alef, .Mem, .Resh],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Alef, .Mem, .Nun, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 74 ∧ verseTotal .Hebrew v0_41 = 6631 := ⟨rfl, rfl⟩

/-- Esther 2:21 (Pym 78, 6285). -/
def v0_42 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Qof, .Tsadi, .PeFinal],
    [.Bet, .Gimel, .Tav, .NunFinal],
    [.Vav, .Tav, .Resh, .Shin],
    [.Shin, .Nun, .Yod],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Shin]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 78 ∧ verseTotal .Hebrew v0_42 = 6285 := ⟨rfl, rfl⟩

/-- Esther 2:22 (Pym 50, 3469). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Dalet, .Ayin],
    [.He, .Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 50 ∧ verseTotal .Hebrew v0_43 = 3469 := ⟨rfl, rfl⟩

/-- Esther 2:23 (Pym 54, 3259). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Vav, .Yod, .Tav, .Lamed, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 54 ∧ verseTotal .Hebrew v0_44 = 3259 := ⟨rfl, rfl⟩

/-- Esther 3:1 (Pym 77, 5359). -/
def v0_45 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Gimel, .Dalet, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Dalet, .Tav, .Alef],
    [.He, .Alef, .Gimel, .Gimel, .Yod],
    [.Vav, .Yod, .Nun, .Shin, .Alef, .He, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 77 ∧ verseTotal .Hebrew v0_45 = 5359 := ⟨rfl, rfl⟩

/-- Esther 3:2 (Pym 73, 4389). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Tav, .Het, .Vav, .Yod, .MemFinal],
    [.Lamed, .He, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Tav, .Het, .Vav, .He]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 73 ∧ verseTotal .Hebrew v0_46 = 4389 := ⟨rfl, rfl⟩

/-- Esther 3:3 (Pym 52, 3752). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .He],
    [.Ayin, .Vav, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 52 ∧ verseTotal .Hebrew v0_47 = 3752 := ⟨rfl, rfl⟩

/-- Esther 3:4 (Pym 81, 3113). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Mem, .Resh, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .He, .Mem, .NunFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.He, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Yod]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 81 ∧ verseTotal .Hebrew v0_48 = 3113 := ⟨rfl, rfl⟩

/-- Esther 3:5 (Pym 40, 2003). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Mem, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Kaf, .Resh, .Ayin],
    [.Vav, .Mem, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.He, .Mem, .NunFinal],
    [.Het, .Mem, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 40 ∧ verseTotal .Hebrew v0_49 = 2003 := ⟨rfl, rfl⟩

/-- Esther 3:6 (Pym 94, 5439). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Zayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.He, .Mem, .NunFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Ayin, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 94 ∧ verseTotal .Hebrew v0_50 = 5439 := ⟨rfl, rfl⟩

/-- Esther 3:7 (Pym 98, 7701). -/
def v0_51 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Nun, .Yod, .Samekh, .NunFinal],
    [.Bet, .Shin, .Nun, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.He, .Pe, .Yod, .Lamed],
    [.Pe, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Vav, .Mem, .Het, .Dalet, .Shin],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 98 ∧ verseTotal .Hebrew v0_51 = 7701 := ⟨rfl, rfl⟩

/-- Esther 3:8 (Pym 110, 7243). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .NunFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Yod, .Shin, .Nun, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Pe, .Zayin, .Resh],
    [.Vav, .Mem, .Pe, .Resh, .Dalet],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .KafFinal],
    [.Vav, .Dalet, .Tav, .Yod, .He, .MemFinal],
    [.Shin, .Nun, .Vav, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Tav, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .Nun, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .Vav, .He],
    [.Lamed, .He, .Nun, .Yod, .Het, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 110 ∧ verseTotal .Hebrew v0_52 = 7243 := ⟨rfl, rfl⟩

/-- Esther 3:9 (Pym 70, 3585). -/
def v0_53 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Kaf, .Tav, .Bet],
    [.Lamed, .Alef, .Bet, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Resh],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Qof, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Gimel, .Nun, .Zayin, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 70 ∧ verseTotal .Hebrew v0_53 = 3585 := ⟨rfl, rfl⟩

/-- Esther 3:10 (Pym 52, 3109). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tet, .Bet, .Ayin, .Tav, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Lamed, .He, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Dalet, .Tav, .Alef],
    [.He, .Alef, .Gimel, .Gimel, .Yod],
    [.Tsadi, .Resh, .Resh],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 52 ∧ verseTotal .Hebrew v0_54 = 3109 := ⟨rfl, rfl⟩

/-- Esther 3:11 (Pym 44, 2332). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Mem, .NunFinal],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Vav],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 44 ∧ verseTotal .Hebrew v0_55 = 2332 := ⟨rfl, rfl⟩

/-- Esther 3:12 (Pym 163, 11160). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Samekh, .Pe, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.He, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Pe, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Ayin, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Kaf, .Kaf, .Tav, .Bet, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Kaf, .Lamed, .Shin, .Vav, .Nun, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Shin],
    [.Nun, .Kaf, .Tav, .Bet],
    [.Vav, .Nun, .Het, .Tav, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 163 ∧ verseTotal .Hebrew v0_56 = 11160 := ⟨rfl, rfl⟩

/-- Esther 3:13 (Pym 121, 7706). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Lamed, .Vav, .Het],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Lamed, .He, .Resh, .Gimel],
    [.Vav, .Lamed, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Tet, .PeFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Shin, .Lamed, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Vav, .Zayin]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 121 ∧ verseTotal .Hebrew v0_57 = 7706 := ⟨rfl, rfl⟩

/-- Esther 3:14 (Pym 59, 3847). -/
def v0_58 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Shin, .Gimel, .NunFinal],
    [.He, .Kaf, .Tav, .Bet],
    [.Lamed, .He, .Nun, .Tav, .NunFinal],
    [.Dalet, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Gimel, .Lamed, .Vav, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Tav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 59 ∧ verseTotal .Hebrew v0_58 = 3847 := ⟨rfl, rfl⟩

/-- Esther 3:15 (Pym 73, 5389). -/
def v0_59 : VerseOf .Hebrew := [
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Dalet, .Het, .Vav, .Pe, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Dalet, .Tav],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Nun, .Bet, .Vav, .Kaf, .He]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 73 ∧ verseTotal .Hebrew v0_59 = 5389 := ⟨rfl, rfl⟩

/-- Esther 4:1 (Pym 77, 5350). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Shin, .Qof],
    [.Vav, .Alef, .Pe, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof],
    [.Zayin, .Ayin, .Qof, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Vav, .Mem, .Resh, .He]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 77 ∧ verseTotal .Hebrew v0_60 = 5350 := ⟨rfl, rfl⟩

/-- Esther 4:2 (Pym 43, 2500). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Bet, .Vav, .Shin],
    [.Shin, .Qof]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 43 ∧ verseTotal .Hebrew v0_61 = 2500 := ⟨rfl, rfl⟩

/-- Esther 4:3 (Pym 78, 3499). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Tav, .Vav],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Alef, .Bet, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Bet, .Kaf, .Yod],
    [.Vav, .Mem, .Samekh, .Pe, .Dalet],
    [.Shin, .Qof],
    [.Vav, .Alef, .Pe, .Resh],
    [.Yod, .Tsadi, .Ayin],
    [.Lamed, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 78 ∧ verseTotal .Hebrew v0_62 = 3499 := ⟨rfl, rfl⟩

/-- Esther 4:4 (Pym 90, 6216). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Yod, .Nun, .He],
    [.Nun, .Ayin, .Resh, .Vav, .Tav],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Samekh, .Resh, .Yod, .Samekh, .Yod, .He],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .He],
    [.Vav, .Tav, .Tav, .Het, .Lamed, .Het, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Bet, .Yod, .Shin],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Lamed, .He, .Samekh, .Yod, .Resh],
    [.Shin, .Qof, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Bet, .Lamed]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 90 ∧ verseTotal .Hebrew v0_63 = 6216 := ⟨rfl, rfl⟩

/-- Esther 4:5 (Pym 64, 4714). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Lamed, .He, .Tav, .KafFinal],
    [.Mem, .Samekh, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Mem, .Yod, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .He],
    [.Vav, .Tav, .Tsadi, .Vav, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Mem, .He],
    [.Zayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .He],
    [.Zayin, .He]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 64 ∧ verseTotal .Hebrew v0_64 = 4714 := ⟨rfl, rfl⟩

/-- Esther 4:6 (Pym 38, 2705). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Het, .Vav, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 38 ∧ verseTotal .Hebrew v0_65 = 2705 := ⟨rfl, rfl⟩

/-- Esther 4:7 (Pym 70, 4880). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Vav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Shin, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .NunFinal],
    [.Lamed, .Shin, .Qof, .Vav, .Lamed],
    [.Ayin, .Lamed],
    [.Gimel, .Nun, .Zayin, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Dalet, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 70 ∧ verseTotal .Hebrew v0_66 = 4880 := ⟨rfl, rfl⟩

/-- Esther 4:8 (Pym 101, 8758). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Tav, .Shin, .Gimel, .NunFinal],
    [.Kaf, .Tav, .Bet],
    [.He, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .He, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .He],
    [.Vav, .Lamed, .Tsadi, .Vav, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Tav, .Het, .Nun, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Bet, .Qof, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 101 ∧ verseTotal .Hebrew v0_67 = 8758 := ⟨rfl, rfl⟩

/-- Esther 4:9 (Pym 28, 2055). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.He, .Tav, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 28 ∧ verseTotal .Hebrew v0_68 = 2055 := ⟨rfl, rfl⟩

/-- Esther 4:10 (Pym 26, 2581). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Lamed, .He, .Tav, .KafFinal],
    [.Vav, .Tav, .Tsadi, .Vav, .He, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 26 ∧ verseTotal .Hebrew v0_69 = 2581 := ⟨rfl, rfl⟩

/-- Esther 4:11 (Pym 153, 9779). -/
def v0_70 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Tsadi, .Resh],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Het, .Tav],
    [.Dalet, .Tav, .Vav],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Yod, .Tet],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .Bet, .Yod, .Tet],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Het, .Yod, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Zayin, .He],
    [.Shin, .Lamed, .Vav, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 153 ∧ verseTotal .Hebrew v0_70 = 9779 := ⟨rfl, rfl⟩

/-- Esther 4:12 (Pym 22, 1621). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Samekh, .Tav, .Resh]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 22 ∧ verseTotal .Hebrew v0_71 = 1621 := ⟨rfl, rfl⟩

/-- Esther 4:13 (Pym 54, 3298). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Dalet, .Mem, .Yod],
    [.Bet, .Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .He, .Mem, .Lamed, .Tet],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 54 ∧ verseTotal .Hebrew v0_72 = 3298 := ⟨rfl, rfl⟩

/-- Esther 4:14 (Pym 91, 6807). -/
def v0_73 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Het, .Resh, .Shin],
    [.Tav, .Het, .Resh, .Yod, .Shin, .Yod],
    [.Bet, .Ayin, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Resh, .Vav, .Het],
    [.Vav, .He, .Tsadi, .Lamed, .He],
    [.Yod, .Ayin, .Mem, .Vav, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Alef, .Tav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Tav, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Alef, .MemFinal],
    [.Lamed, .Ayin, .Tav],
    [.Kaf, .Zayin, .Alef, .Tav],
    [.He, .Gimel, .Ayin, .Tav],
    [.Lamed, .Mem, .Lamed, .Kaf, .Vav, .Tav]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 91 ∧ verseTotal .Hebrew v0_73 = 6807 := ⟨rfl, rfl⟩

/-- Esther 4:15 (Pym 21, 1960). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 21 ∧ verseTotal .Hebrew v0_74 = 1960 := ⟨rfl, rfl⟩

/-- Esther 4:16 (Pym 122, 8351). -/
def v0_75 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Kaf, .Nun, .Vav, .Samekh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Vav, .Tsadi, .Vav, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Tav, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Nun, .Ayin, .Resh, .Tav, .Yod],
    [.Alef, .Tsadi, .Vav, .MemFinal],
    [.Kaf, .NunFinal],
    [.Vav, .Bet, .Kaf, .NunFinal],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Dalet, .Tav],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Bet, .Dalet, .Tav, .Yod]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 122 ∧ verseTotal .Hebrew v0_75 = 8351 := ⟨rfl, rfl⟩

/-- Esther 4:17 (Pym 32, 2797). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Samekh, .Tav, .Resh]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 32 ∧ verseTotal .Hebrew v0_76 = 2797 := ⟨rfl, rfl⟩

/-- Esther 5:1 (Pym 101, 8146). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Tav, .Lamed, .Bet, .Shin],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Pe, .Nun, .Yod, .Mem, .Yod, .Tav],
    [.Nun, .Kaf, .Het],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Nun, .Kaf, .Het],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 101 ∧ verseTotal .Hebrew v0_77 = 8146 := ⟨rfl, rfl⟩

/-- Esther 5:2 (Pym 99, 8749). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Mem, .Dalet, .Tav],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Nun, .Shin, .Alef, .He],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Vav, .Shin, .Tet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Tav],
    [.Shin, .Resh, .Bet, .Yod, .Tet],
    [.He, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Tav, .Qof, .Resh, .Bet],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Tav, .Gimel, .Ayin],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Shin, .Resh, .Bet, .Yod, .Tet]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 99 ∧ verseTotal .Hebrew v0_78 = 8749 := ⟨rfl, rfl⟩

/-- Esther 5:3 (Pym 50, 3365). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Mem, .He],
    [.Bet, .Qof, .Shin, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 50 ∧ verseTotal .Hebrew v0_79 = 3365 := ⟨rfl, rfl⟩

/-- Esther 5:4 (Pym 53, 3945). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Bet, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 53 ∧ verseTotal .Hebrew v0_80 = 3945 := ⟨rfl, rfl⟩

/-- Esther 5:5 (Pym 62, 6106). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Alef, .Samekh, .Tav, .Resh]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 62 ∧ verseTotal .Hebrew v0_81 = 6106 := ⟨rfl, rfl⟩

/-- Esther 5:6 (Pym 60, 5559). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Bet, .Mem, .Shin, .Tav, .He],
    [.He, .Yod, .Yod, .NunFinal],
    [.Mem, .He],
    [.Shin, .Alef, .Lamed, .Tav, .KafFinal],
    [.Vav, .Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Bet, .Qof, .Shin, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Shin]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 60 ∧ verseTotal .Hebrew v0_82 = 5559 := ⟨rfl, rfl⟩

/-- Esther 5:7 (Pym 24, 3393). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Vav, .Bet, .Qof, .Shin, .Tav, .Yod]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 24 ∧ verseTotal .Hebrew v0_83 = 3393 := ⟨rfl, rfl⟩

/-- Esther 5:8 (Pym 98, 8032). -/
def v0_84 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Bet, .Qof, .Shin, .Tav, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Mem, .Het, .Resh],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 98 ∧ verseTotal .Hebrew v0_84 = 8032 := ⟨rfl, rfl⟩

/-- Esther 5:9 (Pym 80, 3786). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Mem, .NunFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Shin, .Mem, .Het],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .Bet],
    [.Vav, .Kaf, .Resh, .Alef, .Vav, .Tav],
    [.He, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Qof, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Zayin, .Ayin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.He, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Het, .Mem, .He]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 80 ∧ verseTotal .Hebrew v0_85 = 3786 := ⟨rfl, rfl⟩

/-- Esther 5:10 (Pym 46, 3585). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Alef, .Pe, .Qof],
    [.He, .Mem, .NunFinal],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Alef, .He, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Shin],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 46 ∧ verseTotal .Hebrew v0_86 = 3585 := ⟨rfl, rfl⟩

/-- Esther 5:11 (Pym 70, 5014). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Ayin, .Shin, .Resh, .Vav],
    [.Vav, .Resh, .Bet],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 70 ∧ verseTotal .Hebrew v0_87 = 5014 := ⟨rfl, rfl⟩

/-- Esther 5:12 (Pym 76, 4933). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .NunFinal],
    [.Alef, .PeFinal],
    [.Lamed, .Alef],
    [.He, .Bet, .Yod, .Alef, .He],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Mem, .Het, .Resh],
    [.Alef, .Nun, .Yod],
    [.Qof, .Resh, .Vav, .Alef],
    [.Lamed, .He],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 76 ∧ verseTotal .Hebrew v0_88 = 4933 := ⟨rfl, rfl⟩

/-- Esther 5:13 (Pym 54, 3526). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Shin, .Vav, .He],
    [.Lamed, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 54 ∧ verseTotal .Hebrew v0_89 = 3526 := ⟨rfl, rfl⟩

/-- Esther 5:14 (Pym 109, 7298). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Zayin, .Resh, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .Vav],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .TsadiFinal],
    [.Gimel, .Bet, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Alef],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Shin, .Mem, .Het],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Ayin, .TsadiFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 109 ∧ verseTotal .Hebrew v0_90 = 7298 := ⟨rfl, rfl⟩

/-- Esther 6:1 (Pym 70, 3760). -/
def v0_91 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Dalet, .Dalet, .He],
    [.Shin, .Nun, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Zayin, .Kaf, .Resh, .Nun, .Vav, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Nun, .Qof, .Resh, .Alef, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 70 ∧ verseTotal .Hebrew v0_91 = 3760 := ⟨rfl, rfl⟩

/-- Esther 6:2 (Pym 76, 6568). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Yod, .Dalet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Gimel, .Tav, .Nun, .Alef],
    [.Vav, .Tav, .Resh, .Shin],
    [.Shin, .Nun, .Yod],
    [.Samekh, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Mem, .Resh, .Yod],
    [.He, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Shin, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 76 ∧ verseTotal .Hebrew v0_92 = 6568 := ⟨rfl, rfl⟩

/-- Esther 6:3 (Pym 66, 4024). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Yod, .Qof, .Resh],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Zayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Vav],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 66 ∧ verseTotal .Hebrew v0_93 = 4024 := ⟨rfl, rfl⟩

/-- Esther 6:4 (Pym 73, 4634). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .Yod],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Vav, .He, .Mem, .NunFinal],
    [.Bet, .Alef],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Het, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Tav, .Lamed, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 73 ∧ verseTotal .Hebrew v0_94 = 4634 := ⟨rfl, rfl⟩

/-- Esther 6:5 (Pym 44, 1675). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.He, .Mem, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Tsadi, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 44 ∧ verseTotal .Hebrew v0_95 = 1675 := ⟨rfl, rfl⟩

/-- Esther 6:6 (Pym 84, 5391). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.He, .Mem, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .NunFinal],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Lamed, .Mem, .Yod],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Yod, .Qof, .Resh],
    [.Yod, .Vav, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 84 ∧ verseTotal .Hebrew v0_96 = 5391 := ⟨rfl, rfl⟩

/-- Esther 6:7 (Pym 32, 1881). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 32 ∧ verseTotal .Hebrew v0_97 = 1881 := ⟨rfl, rfl⟩

/-- Esther 6:8 (Pym 64, 5497). -/
def v0_98 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Lamed, .Bet, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Shin],
    [.Bet, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Kaf, .Tav, .Resh],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin, .Vav]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 64 ∧ verseTotal .Hebrew v0_98 = 5497 := ⟨rfl, rfl⟩

/-- Esther 6:9 (Pym 124, 8345). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Vav, .NunFinal],
    [.He, .Lamed, .Bet, .Vav, .Shin],
    [.Vav, .He, .Samekh, .Vav, .Samekh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .Shin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Pe, .Resh, .Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Lamed, .Bet, .Yod, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav],
    [.Vav, .He, .Resh, .Kaf, .Yod, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Vav, .Samekh],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 124 ∧ verseTotal .Hebrew v0_99 = 8345 := ⟨rfl, rfl⟩

/-- Esther 6:10 (Pym 89, 6968). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Mem, .NunFinal],
    [.Mem, .He, .Resh],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.He, .Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Pe, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 89 ∧ verseTotal .Hebrew v0_100 = 6968 := ⟨rfl, rfl⟩

/-- Esther 6:11 (Pym 86, 5642). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Mem, .NunFinal],
    [.Alef, .Tav],
    [.He, .Lamed, .Bet, .Vav, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Samekh, .Vav, .Samekh],
    [.Vav, .Yod, .Lamed, .Bet, .Shin],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Yod, .Resh, .Kaf, .Yod, .Bet, .He, .Vav],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Yod, .Qof, .Resh, .Vav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 86 ∧ verseTotal .Hebrew v0_101 = 5642 := ⟨rfl, rfl⟩

/-- Esther 6:12 (Pym 43, 2624). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Nun, .Dalet, .Het, .PeFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Alef, .Bet, .Lamed],
    [.Vav, .Het, .Pe, .Vav, .Yod],
    [.Resh, .Alef, .Shin]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 43 ∧ verseTotal .Hebrew v0_102 = 2624 := ⟨rfl, rfl⟩

/-- Esther 6:13 (Pym 115, 8110). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.He, .Mem, .NunFinal],
    [.Lamed, .Zayin, .Resh, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .He, .Bet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Het, .Kaf, .Mem, .Yod, .Vav],
    [.Vav, .Zayin, .Resh, .Shin],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .MemFinal],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Lamed, .Vav, .Tav],
    [.Lamed, .Nun, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Vav, .Lamed],
    [.Tav, .Pe, .Vav, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 115 ∧ verseTotal .Hebrew v0_103 = 8110 := ⟨rfl, rfl⟩

/-- Esther 6:14 (Pym 62, 4388). -/
def v0_104 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Samekh, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .Yod, .Ayin, .Vav],
    [.Vav, .Yod, .Bet, .He, .Lamed, .Vav],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Alef, .Samekh, .Tav, .Resh]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 62 ∧ verseTotal .Hebrew v0_104 = 4388 := ⟨rfl, rfl⟩

/-- Esther 7:1 (Pym 28, 2222). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Ayin, .MemFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 28 ∧ verseTotal .Hebrew v0_105 = 2222 := ⟨rfl, rfl⟩

/-- Esther 7:2 (Pym 79, 7176). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Mem, .Shin, .Tav, .He],
    [.He, .Yod, .Yod, .NunFinal],
    [.Mem, .He],
    [.Shin, .Alef, .Lamed, .Tav, .KafFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Bet, .Qof, .Shin, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Vav, .Tav, .Ayin, .Shin]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 79 ∧ verseTotal .Hebrew v0_106 = 7176 := ⟨rfl, rfl⟩

/-- Esther 7:3 (Pym 75, 6153). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Bet, .Bet, .Qof, .Shin, .Tav, .Yod]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 75 ∧ verseTotal .Hebrew v0_107 = 6153 := ⟨rfl, rfl⟩

/-- Esther 7:4 (Pym 79, 4528). -/
def v0_108 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Mem, .Kaf, .Resh, .Nun, .Vav],
    [.Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .Yod],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Lamed, .He, .Resh, .Vav, .Gimel],
    [.Vav, .Lamed, .Alef, .Bet, .Dalet],
    [.Vav, .Alef, .Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Nun, .Mem, .Kaf, .Resh, .Nun, .Vav],
    [.He, .Het, .Resh, .Shin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.He, .Tsadi, .Resh],
    [.Shin, .Vav, .He],
    [.Bet, .Nun, .Zayin, .Qof],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 79 ∧ verseTotal .Hebrew v0_108 = 4528 := ⟨rfl, rfl⟩

/-- Esther 7:5 (Pym 63, 3828). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Zayin, .He],
    [.Vav, .Alef, .Yod],
    [.Zayin, .He],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef, .Vav],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 63 ∧ verseTotal .Hebrew v0_109 = 3828 := ⟨rfl, rfl⟩

/-- Esther 7:6 (Pym 51, 3355). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Tsadi, .Resh],
    [.Vav, .Alef, .Vav, .Yod, .Bet],
    [.He, .Mem, .NunFinal],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Vav, .He, .Mem, .NunFinal],
    [.Nun, .Bet, .Ayin, .Tav],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 51 ∧ verseTotal .Hebrew v0_110 = 3355 := ⟨rfl, rfl⟩

/-- Esther 7:7 (Pym 84, 6076). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Qof, .MemFinal],
    [.Bet, .Het, .Mem, .Tav, .Vav],
    [.Mem, .Mem, .Shin, .Tav, .He],
    [.He, .Yod, .Yod, .NunFinal],
    [.Alef, .Lamed],
    [.Gimel, .Nun, .Tav],
    [.He, .Bet, .Yod, .Tav, .NunFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Bet, .Qof, .Shin],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .Vav],
    [.Mem, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Kaf, .Lamed, .Tav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Mem, .Alef, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 84 ∧ verseTotal .Hebrew v0_111 = 6076 := ⟨rfl, rfl⟩

/-- Esther 7:8 (Pym 108, 6988). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Bet],
    [.Mem, .Gimel, .Nun, .Tav],
    [.He, .Bet, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Shin, .Tav, .He],
    [.He, .Yod, .Yod, .NunFinal],
    [.Vav, .He, .Mem, .NunFinal],
    [.Nun, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Gimel, .MemFinal],
    [.Lamed, .Kaf, .Bet, .Vav, .Shin],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Pe, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Het, .Pe, .Vav]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 108 ∧ verseTotal .Hebrew v0_112 = 6988 := ⟨rfl, rfl⟩

/-- Esther 7:9 (Pym 107, 5729). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Resh, .Bet, .Vav, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Samekh, .Resh, .Yod, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Gimel, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .NunFinal],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Tet, .Vav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Dalet],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Mem, .NunFinal],
    [.Gimel, .Bet, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Lamed, .He, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 107 ∧ verseTotal .Hebrew v0_113 = 5729 := ⟨rfl, rfl⟩

/-- Esther 7:10 (Pym 40, 2997). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Het, .Mem, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Shin, .Kaf, .Kaf, .He]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 40 ∧ verseTotal .Hebrew v0_114 = 2997 := ⟨rfl, rfl⟩

/-- Esther 8:1 (Pym 85, 5128). -/
def v0_115 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .NunFinal],
    [.Tsadi, .Resh, .Resh],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Mem, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .He]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 85 ∧ verseTotal .Hebrew v0_115 = 5128 := ⟨rfl, rfl⟩

/-- Esther 8:2 (Pym 61, 5646). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Tet, .Bet, .Ayin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Mem, .He, .Mem, .NunFinal],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .NunFinal]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 61 ∧ verseTotal .Hebrew v0_116 = 5646 := ⟨rfl, rfl⟩

/-- Esther 8:3 (Pym 90, 8062). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Vav, .Samekh, .PeFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Tav, .Dalet, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Bet, .KafFinal],
    [.Vav, .Tav, .Tav, .Het, .Nun, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Tav],
    [.He, .Mem, .NunFinal],
    [.He, .Alef, .Gimel, .Gimel, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 90 ∧ verseTotal .Hebrew v0_117 = 8062 := ⟨rfl, rfl⟩

/-- Esther 8:4 (Pym 45, 4040). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Tet],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Alef, .Tav],
    [.Shin, .Resh, .Bet, .Tet],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Tav, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 45 ∧ verseTotal .Hebrew v0_118 = 4040 := ⟨rfl, rfl⟩

/-- Esther 8:5 (Pym 133, 8504). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Kaf, .Shin, .Resh],
    [.He, .Dalet, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Tet, .Vav, .Bet, .He],
    [.Alef, .Nun, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Yod, .Kaf, .Tav, .Bet],
    [.Lamed, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Mem, .Het, .Shin, .Bet, .Tav],
    [.He, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Dalet, .Tav, .Alef],
    [.He, .Alef, .Gimel, .Gimel, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 133 ∧ verseTotal .Hebrew v0_119 = 8504 := ⟨rfl, rfl⟩

/-- Esther 8:6 (Pym 60, 3505). -/
def v0_120 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Yod, .Kaf, .Kaf, .He],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Yod, .Kaf, .Kaf, .He],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .Bet, .Dalet, .NunFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Yod]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 60 ∧ verseTotal .Hebrew v0_120 = 3505 := ⟨rfl, rfl⟩

/-- Esther 8:7 (Pym 87, 6586). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Shin],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Lamed, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.Vav, .Alef, .Tav, .Vav],
    [.Tav, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 87 ∧ verseTotal .Hebrew v0_121 = 6586 := ⟨rfl, rfl⟩

/-- Esther 8:8 (Pym 91, 6127). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Kaf, .Tav, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Het, .Tav, .Mem, .Vav],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Tav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Kaf, .Tav, .Bet],
    [.Bet, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Nun, .Het, .Tav, .Vav, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .Shin, .Yod, .Bet]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 91 ∧ verseTotal .Hebrew v0_122 = 6127 := ⟨rfl, rfl⟩

/-- Esther 8:9 (Pym 193, 12204). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Samekh, .Pe, .Resh, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Samekh, .Yod, .Vav, .NunFinal],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Mem, .He, .Dalet, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.Kaf, .Vav, .Shin],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Kaf, .Kaf, .Tav, .Bet, .He],
    [.Vav, .Ayin, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Kaf, .Lamed, .Shin, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Tav, .Bet, .MemFinal],
    [.Vav, .Kaf, .Lamed, .Shin, .Vav, .Nun, .MemFinal]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 193 ∧ verseTotal .Hebrew v0_123 = 12204 := ⟨rfl, rfl⟩

/-- Esther 8:10 (Pym 82, 6163). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Shin],
    [.Vav, .Yod, .Het, .Tav, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.He, .Resh, .Kaf, .Shin],
    [.He, .Alef, .Het, .Shin, .Tav, .Resh, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Resh, .Mem, .Kaf, .Yod, .MemFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 82 ∧ verseTotal .Hebrew v0_124 = 6163 := ⟨rfl, rfl⟩

/-- Esther 8:11 (Pym 101, 6342). -/
def v0_125 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Lamed, .He, .Qof, .He, .Lamed],
    [.Vav, .Lamed, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Vav, .Lamed, .He, .Resh, .Gimel],
    [.Vav, .Lamed, .Alef, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Ayin, .MemFinal],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tet, .PeFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Vav, .Zayin]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 101 ∧ verseTotal .Hebrew v0_125 = 6342 := ⟨rfl, rfl⟩

/-- Esther 8:12 (Pym 56, 4603). -/
def v0_126 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 56 ∧ verseTotal .Hebrew v0_126 = 4603 := ⟨rfl, rfl⟩

/-- Esther 8:13 (Pym 81, 4282). -/
def v0_127 : VerseOf .Hebrew := [
    [.Pe, .Tav, .Shin, .Gimel, .NunFinal],
    [.He, .Kaf, .Tav, .Bet],
    [.Lamed, .He, .Nun, .Tav, .NunFinal],
    [.Dalet, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Gimel, .Lamed, .Vav, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Yod, .Vav, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Nun, .Qof, .MemFinal],
    [.Mem, .Alef, .Yod, .Bet, .Yod, .He, .MemFinal]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 81 ∧ verseTotal .Hebrew v0_127 = 4282 := ⟨rfl, rfl⟩

/-- Esther 8:14 (Pym 65, 4607). -/
def v0_128 : VerseOf .Hebrew := [
    [.He, .Resh, .Tsadi, .Yod, .MemFinal],
    [.Resh, .Kaf, .Bet, .Yod],
    [.He, .Resh, .Kaf, .Shin],
    [.He, .Alef, .Het, .Shin, .Tav, .Resh, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Bet, .He, .Lamed, .Yod, .MemFinal],
    [.Vav, .Dalet, .Het, .Vav, .Pe, .Yod, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .He, .Dalet, .Tav],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 65 ∧ verseTotal .Hebrew v0_128 = 4607 := ⟨rfl, rfl⟩

/-- Esther 8:15 (Pym 82, 5829). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Lamed, .Bet, .Vav, .Shin],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Het, .Vav, .Resh],
    [.Vav, .Ayin, .Tet, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .Kaf, .Resh, .Yod, .KafFinal],
    [.Bet, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Shin, .Vav, .Shin, .NunFinal],
    [.Tsadi, .He, .Lamed, .He],
    [.Vav, .Shin, .Mem, .Het, .He]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 82 ∧ verseTotal .Hebrew v0_129 = 5829 := ⟨rfl, rfl⟩

/-- Esther 8:16 (Pym 28, 2068). -/
def v0_130 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .He],
    [.Alef, .Vav, .Resh, .He],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Vav, .Shin, .Shin, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 28 ∧ verseTotal .Hebrew v0_130 = 2068 := ⟨rfl, rfl⟩

/-- Esther 8:17 (Pym 115, 6117). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Tav, .Vav],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Shin, .Shin, .Vav, .NunFinal],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Yod, .He, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Pe, .Het, .Dalet],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 115 ∧ verseTotal .Hebrew v0_131 = 6117 := ⟨rfl, rfl⟩

/-- Esther 9:1 (Pym 123, 8378). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Het, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Bet, .Shin, .Lamed, .Vav, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Gimel, .Yod, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Dalet, .Tav, .Vav],
    [.Lamed, .He, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Resh, .Vav],
    [.Alef, .Yod, .Bet, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .Tet],
    [.Bet, .He, .MemFinal],
    [.Vav, .Nun, .He, .Pe, .Vav, .KafFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Lamed, .Tet, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Shin, .Nun, .Alef, .Yod, .He, .MemFinal]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 123 ∧ verseTotal .Hebrew v0_132 = 8378 := ⟨rfl, rfl⟩

/-- Esther 9:2 (Pym 87, 4936). -/
def v0_133 : VerseOf .Hebrew := [
    [.Nun, .Qof, .He, .Lamed, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Yod, .Dalet],
    [.Bet, .Mem, .Bet, .Qof, .Shin, .Yod],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Pe, .Het, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 87 ∧ verseTotal .Hebrew v0_133 = 4936 := ⟨rfl, rfl⟩

/-- Esther 9:3 (Pym 80, 5031). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Vav, .He, .Alef, .Het, .Shin, .Dalet, .Resh, .Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Pe, .Het, .Dalet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 80 ∧ verseTotal .Hebrew v0_134 = 5031 := ⟨rfl, rfl⟩

/-- Esther 9:4 (Pym 58, 2636). -/
def v0_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.Kaf, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 58 ∧ verseTotal .Hebrew v0_135 = 2636 := ⟨rfl, rfl⟩

/-- Esther 9:5 (Pym 53, 2395). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Mem, .Kaf, .Tav],
    [.Het, .Resh, .Bet],
    [.Vav, .He, .Resh, .Gimel],
    [.Vav, .Alef, .Bet, .Dalet, .NunFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Shin, .Nun, .Alef, .Yod, .He, .MemFinal],
    [.Kaf, .Resh, .Tsadi, .Vav, .Nun, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 53 ∧ verseTotal .Hebrew v0_136 = 2395 := ⟨rfl, rfl⟩

/-- Esther 9:6 (Pym 36, 2299). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.He, .Resh, .Gimel, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 36 ∧ verseTotal .Hebrew v0_137 = 2299 := ⟨rfl, rfl⟩

/-- Esther 9:7 (Pym 26, 2968). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Shin, .Nun, .Dalet, .Tav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Lamed, .Pe, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Samekh, .Pe, .Tav, .Alef]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 26 ∧ verseTotal .Hebrew v0_138 = 2968 := ⟨rfl, rfl⟩

/-- Esther 9:8 (Pym 25, 2570). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Vav, .Resh, .Tav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Alef, .Dalet, .Lamed, .Yod, .Alef],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Yod, .Dalet, .Tav, .Alef]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 25 ∧ verseTotal .Hebrew v0_139 = 2570 := ⟨rfl, rfl⟩

/-- Esther 9:9 (Pym 32, 3569). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Pe, .Resh, .Mem, .Shin, .Tav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Yod, .Samekh, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.Vav, .Yod, .Zayin, .Tav, .Alef]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 32 ∧ verseTotal .Hebrew v0_140 = 3569 := ⟨rfl, rfl⟩

/-- Esther 9:10 (Pym 47, 3265). -/
def v0_141 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Dalet, .Tav, .Alef],
    [.Tsadi, .Resh, .Resh],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Vav, .Bet, .Bet, .Zayin, .He],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 47 ∧ verseTotal .Hebrew v0_141 = 3265 := ⟨rfl, rfl⟩

/-- Esther 9:11 (Pym 39, 1872). -/
def v0_142 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Mem, .Samekh, .Pe, .Resh],
    [.He, .He, .Resh, .Vav, .Gimel, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 39 ∧ verseTotal .Hebrew v0_142 = 1872 := ⟨rfl, rfl⟩

/-- Esther 9:12 (Pym 116, 9596). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.He, .Bet, .Yod, .Resh, .He],
    [.He, .Resh, .Gimel, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Dalet],
    [.Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Bet, .Shin, .Alef, .Resh],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Mem, .He],
    [.Shin, .Alef, .Lamed, .Tav, .KafFinal],
    [.Vav, .Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .He],
    [.Bet, .Qof, .Shin, .Tav, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Tav, .Ayin, .Shin]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 116 ∧ verseTotal .Hebrew v0_143 = 9596 := ⟨rfl, rfl⟩

/-- Esther 9:13 (Pym 78, 7162). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tet, .Vav, .Bet],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Dalet, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Yod, .Tav, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 78 ∧ verseTotal .Hebrew v0_144 = 7162 := ⟨rfl, rfl⟩

/-- Esther 9:14 (Pym 45, 5171). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .He, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Vav, .Tav, .Nun, .Tav, .NunFinal],
    [.Dalet, .Tav],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Bet, .Nun, .Yod],
    [.He, .Mem, .NunFinal],
    [.Tav, .Lamed, .Vav]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 45 ∧ verseTotal .Hebrew v0_145 = 5171 := ⟨rfl, rfl⟩

/-- Esther 9:15 (Pym 80, 6030). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .He, .Lamed, .Vav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Yod, .He, .Resh, .Gimel, .Vav],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Bet, .Zayin, .He],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 80 ∧ verseTotal .Hebrew v0_146 = 6030 := ⟨rfl, rfl⟩

/-- Esther 9:16 (Pym 91, 5120). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Resh],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Nun, .Qof, .He, .Lamed, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Nun, .Vav, .Het],
    [.Mem, .Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Resh, .Gimel],
    [.Bet, .Shin, .Nun, .Alef, .Yod, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Bet, .Bet, .Zayin, .He],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 91 ∧ verseTotal .Hebrew v0_147 = 5120 := ⟨rfl, rfl⟩

/-- Esther 9:17 (Pym 52, 4686). -/
def v0_148 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Nun, .Vav, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Shin, .Mem, .Het, .He]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 52 ∧ verseTotal .Hebrew v0_148 = 4686 := ⟨rfl, rfl⟩

/-- Esther 9:18 (Pym 77, 6476). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He, .Vav, .Dalet, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Vav, .Shin, .NunFinal],
    [.Nun, .Qof, .He, .Lamed, .Vav],
    [.Bet, .Shin, .Lamed, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Nun, .Vav, .Het],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Shin, .Mem, .Het, .He]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 77 ∧ verseTotal .Hebrew v0_149 = 6476 := ⟨rfl, rfl⟩

/-- Esther 9:19 (Pym 92, 6908). -/
def v0_150 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Pe, .Resh, .Vav, .Zayin, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Mem, .Shin, .Tav, .He],
    [.Vav, .Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Mem, .Shin, .Lamed, .Vav, .Het],
    [.Mem, .Nun, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 92 ∧ verseTotal .Hebrew v0_150 = 6908 := ⟨rfl, rfl⟩

/-- Esther 9:20 (Pym 81, 5037). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Dalet, .Yod, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.He, .Qof, .Resh, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Het, .Vav, .Qof, .Yod, .MemFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 81 ∧ verseTotal .Hebrew v0_151 = 5037 := ⟨rfl, rfl⟩

/-- Esther 9:21 (Pym 63, 5220). -/
def v0_152 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Alef, .Dalet, .Resh],
    [.Vav, .Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Bet, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Nun, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 63 ∧ verseTotal .Hebrew v0_152 = 5220 := ⟨rfl, rfl⟩

/-- Esther 9:22 (Pym 119, 7630). -/
def v0_153 : VerseOf .Hebrew := [
    [.Kaf, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Vav],
    [.Bet, .He, .MemFinal],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Alef, .Vav, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Het, .Dalet, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .He, .Pe, .KafFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Yod, .Gimel, .Vav, .NunFinal],
    [.Lamed, .Shin, .Mem, .Het, .He],
    [.Vav, .Mem, .Alef, .Bet, .Lamed],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Yod, .Mem, .Yod],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Shin, .Mem, .Het, .He],
    [.Vav, .Mem, .Shin, .Lamed, .Vav, .Het],
    [.Mem, .Nun, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Mem, .Tav, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Bet, .Yod, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 119 ∧ verseTotal .Hebrew v0_153 = 7630 := ⟨rfl, rfl⟩

/-- Esther 9:23 (Pym 44, 3665). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Bet, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Lamed, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 44 ∧ verseTotal .Hebrew v0_154 = 3665 := ⟨rfl, rfl⟩

/-- Esther 9:24 (Pym 72, 2707). -/
def v0_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .NunFinal],
    [.Bet, .NunFinal],
    [.He, .Mem, .Dalet, .Tav, .Alef],
    [.He, .Alef, .Gimel, .Gimel, .Yod],
    [.Tsadi, .Resh, .Resh],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Dalet, .MemFinal],
    [.Vav, .He, .Pe, .Yod, .Lamed],
    [.Pe, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .He, .Mem, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Dalet, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 72 ∧ verseTotal .Hebrew v0_155 = 2707 := ⟨rfl, rfl⟩

/-- Esther 9:25 (Pym 76, 5518). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Bet, .Alef, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Mem, .Resh],
    [.Ayin, .MemFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Yod, .Shin, .Vav, .Bet],
    [.Mem, .Het, .Shin, .Bet, .Tav, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Tav, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 76 ∧ verseTotal .Hebrew v0_156 = 5518 := ⟨rfl, rfl⟩

/-- Esther 9:26 (Pym 74, 3901). -/
def v0_157 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Pe, .Vav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.He, .Pe, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Gimel, .Resh, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Mem, .He],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Kaf, .He],
    [.Vav, .Mem, .He],
    [.He, .Gimel, .Yod, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 74 ∧ verseTotal .Hebrew v0_157 = 3901 := ⟨rfl, rfl⟩

/-- Esther 9:27 (Pym 95, 4920). -/
def v0_158 : VerseOf .Hebrew := [
    [.Qof, .Yod, .Mem, .Vav],
    [.Vav, .Qof, .Bet, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Vav, .Resh],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Kaf, .Tav, .Bet, .MemFinal],
    [.Vav, .Kaf, .Zayin, .Mem, .Nun, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Nun, .He]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 95 ∧ verseTotal .Hebrew v0_158 = 4920 := ⟨rfl, rfl⟩

/-- Esther 9:28 (Pym 110, 5231). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Nun, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Nun, .Ayin, .Shin, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Mem, .Shin, .Pe, .Het, .He],
    [.Vav, .Mem, .Shin, .Pe, .Het, .He],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Mem, .Dalet, .Yod, .Nun, .He],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Mem, .Yod],
    [.He, .Pe, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Zayin, .Kaf, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .PeFinal],
    [.Mem, .Zayin, .Resh, .Ayin, .MemFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 110 ∧ verseTotal .Hebrew v0_159 = 5231 := ⟨rfl, rfl⟩

/-- Esther 9:29 (Pym 66, 6107). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Tav, .Bet],
    [.Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Het, .Yod, .Lamed],
    [.Vav, .Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Qof, .PeFinal],
    [.Lamed, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Gimel, .Resh, .Tav],
    [.He, .Pe, .Vav, .Resh, .Yod, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 66 ∧ verseTotal .Hebrew v0_160 = 6107 := ⟨rfl, rfl⟩

/-- Esther 9:30 (Pym 65, 4451). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Samekh, .Pe, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .He],
    [.Mem, .Dalet, .Yod, .Nun, .He],
    [.Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 65 ∧ verseTotal .Hebrew v0_161 = 4451 := ⟨rfl, rfl⟩

/-- Esther 9:31 (Pym 95, 6134). -/
def v0_162 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Mem, .Yod],
    [.He, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Zayin, .Mem, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.Vav, .Alef, .Samekh, .Tav, .Resh],
    [.He, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Qof, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tsadi, .Mem, .Vav, .Tav],
    [.Vav, .Zayin, .Ayin, .Qof, .Tav, .MemFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 95 ∧ verseTotal .Hebrew v0_162 = 6134 := ⟨rfl, rfl⟩

/-- Esther 9:32 (Pym 34, 2510). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Resh],
    [.Qof, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Pe, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Nun, .Kaf, .Tav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 34 ∧ verseTotal .Hebrew v0_163 = 2510 := ⟨rfl, rfl⟩

/-- Esther 10:1 (Pym 28, 1838). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Resh, .Shin],
    [.Mem, .Samekh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .Yod],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 28 ∧ verseTotal .Hebrew v0_164 = 1838 := ⟨rfl, rfl⟩

/-- Esther 10:2 (Pym 81, 5872). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Tav, .Qof, .Pe, .Vav],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Tav, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Tav],
    [.Gimel, .Dalet, .Lamed, .Tav],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Dalet, .Lamed, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .MemFinal],
    [.Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Resh, .Samekh]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 81 ∧ verseTotal .Hebrew v0_165 = 5872 := ⟨rfl, rfl⟩

/-- Esther 10:3 (Pym 77, 4021). -/
def v0_166 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Resh, .Dalet, .Kaf, .Yod],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod],
    [.Mem, .Shin, .Nun, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Het, .Shin, .Vav, .Resh, .Vav, .Shin],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Vav, .Resh, .Tsadi, .Vav, .Yod],
    [.Lamed, .Resh, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.Dalet, .Resh, .Shin],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 77 ∧ verseTotal .Hebrew v0_166 = 4021 := ⟨rfl, rfl⟩
