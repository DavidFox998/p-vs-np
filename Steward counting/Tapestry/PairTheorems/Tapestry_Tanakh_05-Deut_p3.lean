/-!
# The Tapestry — Tanakh 05-Deut, part 3 of 3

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


/-- Deuteronomy 29:13 (Pym 41, 3587). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 41 ∧ verseTotal .Hebrew v2_0 = 3587 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:14 (Pym 59, 3359). -/
def v2_1 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Nun, .Vav],
    [.Pe, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Ayin, .Mem, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Pe, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 59 ∧ verseTotal .Hebrew v2_1 = 3359 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:15 (Pym 57, 5755). -/
def v2_2 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Resh, .Tav, .MemFinal]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 57 ∧ verseTotal .Hebrew v2_2 = 5755 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:16 (Pym 43, 3145). -/
def v2_3 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .He, .MemFinal]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 43 ∧ verseTotal .Hebrew v2_3 = 3145 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:17 (Pym 97, 6295). -/
def v2_4 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Shin],
    [.Bet, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Alef, .Vav],
    [.Mem, .Shin, .Pe, .Het, .He],
    [.Alef, .Vav],
    [.Shin, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Pe, .Nun, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Shin],
    [.Bet, .Kaf, .MemFinal],
    [.Shin, .Resh, .Shin],
    [.Pe, .Resh, .He],
    [.Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Ayin, .Nun, .He]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 97 ∧ verseTotal .Hebrew v2_4 = 6295 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:18 (Pym 81, 5632). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Alef, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Tav, .Bet, .Resh, .KafFinal],
    [.Bet, .Lamed, .Bet, .Bet, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Resh, .Resh, .Vav, .Tav],
    [.Lamed, .Bet, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Samekh, .Pe, .Vav, .Tav],
    [.He, .Resh, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Tsadi, .Mem, .Alef, .He]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 81 ∧ verseTotal .Hebrew v2_5 = 5632 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:19 (Pym 91, 4951). -/
def v2_6 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Samekh, .Lamed, .Het],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Ayin, .Shin, .NunFinal],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Qof, .Nun, .Alef, .Tav, .Vav],
    [.Bet, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Resh, .Bet, .Tsadi, .He],
    [.Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Lamed, .He],
    [.He, .Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Mem, .Het, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 91 ∧ verseTotal .Hebrew v2_6 = 4951 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:20 (Pym 57, 3883). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Dalet, .Yod, .Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Ayin, .He],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Lamed, .Vav, .Tav],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .He]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 57 ∧ verseTotal .Hebrew v2_7 = 3883 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:21 (Pym 94, 6122). -/
def v2_8 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.He, .Dalet, .Vav, .Resh],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Lamed, .Alef, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 94 ∧ verseTotal .Hebrew v2_8 = 6122 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:22 (Pym 90, 5953). -/
def v2_9 : VerseOf .Hebrew := [
    [.Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Vav, .Mem, .Lamed, .Het],
    [.Shin, .Resh, .Pe, .He],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Mem, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Alef, .Dalet, .Mem, .He],
    [.Vav, .Tsadi, .Bet, .Yod, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Pe, .Vav],
    [.Vav, .Bet, .Het, .Mem, .Tav, .Vav]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 90 ∧ verseTotal .Hebrew v2_9 = 5953 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:23 (Pym 50, 2106). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Kaf, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Mem, .He],
    [.Het, .Resh, .Yod],
    [.He, .Alef, .PeFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Zayin, .He]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 50 ∧ verseTotal .Hebrew v2_10 = 2106 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:24 (Pym 60, 5010). -/
def v2_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .Mem, .MemFinal],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 60 ∧ verseTotal .Hebrew v2_11 = 5010 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:25 (Pym 55, 2324). -/
def v2_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Qof],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 55 ∧ verseTotal .Hebrew v2_12 = 2324 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:26 (Pym 49, 2222). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .Lamed, .Lamed, .He],
    [.He, .Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 49 ∧ verseTotal .Hebrew v2_13 = 2222 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:27 (Pym 56, 3302). -/
def v2_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .MemFinal],
    [.Bet, .Alef, .PeFinal],
    [.Vav, .Bet, .Het, .Mem, .He],
    [.Vav, .Bet, .Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Het, .Resh, .Tav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 56 ∧ verseTotal .Hebrew v2_14 = 3302 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:28 (Pym 61, 4729). -/
def v2_15 : VerseOf .Hebrew := [
    [.He, .Nun, .Samekh, .Tav, .Resh, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .He, .Nun, .Gimel, .Lamed, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 61 ∧ verseTotal .Hebrew v2_15 = 4729 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:1 (Pym 88, 4415). -/
def v2_16 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Vav, .He, .Qof, .Lamed, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Bet, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Yod, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Mem, .He]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 88 ∧ verseTotal .Hebrew v2_16 = 4415 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:2 (Pym 65, 3805). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 65 ∧ verseTotal .Hebrew v2_17 = 3805 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:3 (Pym 60, 3727). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .KafFinal],
    [.Vav, .Resh, .Het, .Mem, .KafFinal],
    [.Vav, .Shin, .Bet],
    [.Vav, .Qof, .Bet, .Tsadi, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Yod, .Tsadi, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Mem, .He]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 60 ∧ verseTotal .Hebrew v2_18 = 3727 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:4 (Pym 44, 1963). -/
def v2_19 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Dalet, .Het, .KafFinal],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .MemFinal],
    [.Yod, .Qof, .Bet, .Tsadi, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Mem, .Shin, .MemFinal],
    [.Yod, .Qof, .Het, .KafFinal]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 44 ∧ verseTotal .Hebrew v2_19 = 1963 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:5 (Pym 56, 3592). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Shin, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .He],
    [.Vav, .He, .Yod, .Tet, .Bet, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .KafFinal],
    [.Mem, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 56 ∧ verseTotal .Hebrew v2_20 = 3592 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:6 (Pym 67, 2749). -/
def v2_21 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 67 ∧ verseTotal .Hebrew v2_21 = 2749 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:7 (Pym 49, 2973). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Resh, .Dalet, .Pe, .Vav, .KafFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 49 ∧ verseTotal .Hebrew v2_22 = 2973 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:8 (Pym 51, 4688). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Shin, .Vav, .Bet],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 51 ∧ verseTotal .Hebrew v2_23 = 4688 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:9 (Pym 94, 6034). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tav, .Yod, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Bet, .Pe, .Resh, .Yod],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Bet, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Vav, .Shin],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Shin],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 94 ∧ verseTotal .Hebrew v2_24 = 6034 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:10 (Pym 85, 5610). -/
def v2_25 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.He, .Kaf, .Tav, .Vav, .Bet, .He],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 85 ∧ verseTotal .Hebrew v2_25 = 5610 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:11 (Pym 49, 2454). -/
def v2_26 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed, .Alef, .Tav],
    [.He, .Vav, .Alef],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Het, .Qof, .He],
    [.He, .Vav, .Alef]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 49 ∧ verseTotal .Hebrew v2_26 = 2454 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:12 (Pym 53, 2941). -/
def v2_27 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Nun, .Ayin, .Shin, .Nun, .He]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 53 ∧ verseTotal .Hebrew v2_27 = 2941 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:13 (Pym 58, 3072). -/
def v2_28 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Nun, .Ayin, .Shin, .Nun, .He]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 58 ∧ verseTotal .Hebrew v2_28 = 3072 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:14 (Pym 32, 1635). -/
def v2_29 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Vav, .Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 32 ∧ verseTotal .Hebrew v2_29 = 1635 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:15 (Pym 43, 3760). -/
def v2_30 : VerseOf .Hebrew := [
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tet, .Vav, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Ayin]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 43 ∧ verseTotal .Hebrew v2_30 = 3760 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:16 (Pym 109, 8041). -/
def v2_31 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Het, .Yod, .Yod, .Tav],
    [.Vav, .Resh, .Bet, .Yod, .Tav],
    [.Vav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 109 ∧ verseTotal .Hebrew v2_31 = 8041 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:17 (Pym 48, 3593). -/
def v2_32 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Nun, .Dalet, .Het, .Tav],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 48 ∧ verseTotal .Hebrew v2_32 = 3593 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:18 (Pym 69, 5202). -/
def v2_33 : VerseOf .Hebrew := [
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Tav, .Alef, .Bet, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Resh, .Yod, .Kaf, .NunFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 69 ∧ verseTotal .Hebrew v2_33 = 5202 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:19 (Pym 83, 6117). -/
def v2_34 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Dalet, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Vav, .Tav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Vav, .He, .Qof, .Lamed, .Lamed, .He],
    [.Vav, .Bet, .Het, .Resh, .Tav],
    [.Bet, .Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .KafFinal]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 83 ∧ verseTotal .Hebrew v2_34 = 6117 := ⟨rfl, rfl⟩

/-- Deuteronomy 30:20 (Pym 100, 5604). -/
def v2_35 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Vav, .Lamed, .Dalet, .Bet, .Qof, .He],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Yod, .Yod, .KafFinal],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 100 ∧ verseTotal .Hebrew v2_35 = 5604 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:1 (Pym 33, 1958). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 33 ∧ verseTotal .Hebrew v2_36 = 1958 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:2 (Pym 76, 3992). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Vav, .Lamed, .Bet, .Vav, .Alef],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 76 ∧ verseTotal .Hebrew v2_37 = 3992 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:3 (Pym 78, 4252). -/
def v2_38 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Vav, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 78 ∧ verseTotal .Hebrew v2_38 = 4252 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:4 (Pym 55, 3681). -/
def v2_39 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Vav, .Lamed, .Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .Lamed, .Alef, .Resh, .Tsadi, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 55 ∧ verseTotal .Hebrew v2_39 = 3681 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:5 (Pym 44, 3397). -/
def v2_40 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 44 ∧ verseTotal .Hebrew v2_40 = 3397 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:6 (Pym 65, 2751). -/
def v2_41 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Alef, .Mem, .Tsadi, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Resh, .Tsadi, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.He, .He, .Lamed, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet, .KafFinal]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 65 ∧ verseTotal .Hebrew v2_41 = 2751 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:7 (Pym 102, 7844). -/
def v2_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Nun, .Het, .Yod, .Lamed, .Nun, .He],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 102 ∧ verseTotal .Hebrew v2_42 = 7844 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:8 (Pym 53, 2440). -/
def v2_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.He, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Tav]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 53 ∧ verseTotal .Hebrew v2_43 = 2440 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:9 (Pym 72, 5450). -/
def v2_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.He, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 72 ∧ verseTotal .Hebrew v2_44 = 5450 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:10 (Pym 45, 3906). -/
def v2_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Dalet],
    [.Shin, .Nun, .Tav],
    [.He, .Shin, .Mem, .Tet, .He],
    [.Bet, .Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 45 ∧ verseTotal .Hebrew v2_45 = 3906 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:11 (Pym 74, 5675). -/
def v2_46 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Vav, .Alef],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 74 ∧ verseTotal .Hebrew v2_46 = 5675 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:12 (Pym 101, 7617). -/
def v2_47 : VerseOf .Hebrew := [
    [.He, .Qof, .He, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal],
    [.Vav, .Gimel, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 101 ∧ verseTotal .Hebrew v2_47 = 7617 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:13 (Pym 92, 6560). -/
def v2_48 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Mem, .Dalet, .Vav],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 92 ∧ verseTotal .Hebrew v2_48 = 6560 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:14 (Pym 87, 4997). -/
def v2_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .NunFinal],
    [.Qof, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Alef, .Tsadi, .Vav, .Nun, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 87 ∧ verseTotal .Hebrew v2_49 = 4997 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:15 (Pym 42, 1627). -/
def v2_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .He, .Lamed],
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 42 ∧ verseTotal .Hebrew v2_50 = 1627 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:16 (Pym 98, 6944). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Nun, .KafFinal],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Qof, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Zayin, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Nun, .Kaf, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Ayin, .Zayin, .Bet, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 98 ∧ verseTotal .Hebrew v2_51 = 6944 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:17 (Pym 110, 6303). -/
def v2_52 : VerseOf .Hebrew := [
    [.Vav, .Het, .Resh, .He],
    [.Alef, .Pe, .Yod],
    [.Bet, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Ayin, .Zayin, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Tav, .Resh, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Mem, .Tsadi, .Alef, .Vav, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 110 ∧ verseTotal .Hebrew v2_52 = 6303 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:18 (Pym 56, 3485). -/
def v2_53 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.He, .Samekh, .Tav, .Resh],
    [.Alef, .Samekh, .Tav, .Yod, .Resh],
    [.Pe, .Nun, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Kaf, .Yod],
    [.Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 56 ∧ verseTotal .Hebrew v2_53 = 3485 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:19 (Pym 77, 6206). -/
def v2_54 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Tav, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Mem, .Dalet, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Yod, .Mem, .He],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Dalet],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 77 ∧ verseTotal .Hebrew v2_54 = 6206 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:20 (Pym 92, 5696). -/
def v2_55 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Vav],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Vav, .Dalet, .Shin, .NunFinal],
    [.Vav, .Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav, .MemFinal],
    [.Vav, .Nun, .Alef, .Tsadi, .Vav, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 92 ∧ verseTotal .Hebrew v2_55 = 5696 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:21 (Pym 115, 10137). -/
def v2_56 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Mem, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Resh, .Bet, .Vav, .Tav],
    [.Vav, .Tsadi, .Resh, .Vav, .Tav],
    [.Vav, .Ayin, .Nun, .Tav, .He],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het],
    [.Mem, .Pe, .Yod],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 115 ∧ verseTotal .Hebrew v2_56 = 10137 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:22 (Pym 43, 3291). -/
def v2_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Lamed, .Mem, .Dalet, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 43 ∧ verseTotal .Hebrew v2_57 = 3291 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:23 (Pym 77, 5397). -/
def v2_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 77 ∧ verseTotal .Hebrew v2_58 = 5397 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:24 (Pym 41, 3944). -/
def v2_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Kaf, .Tav, .Bet],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 41 ∧ verseTotal .Hebrew v2_59 = 3944 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:25 (Pym 34, 2476). -/
def v2_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 34 ∧ verseTotal .Hebrew v2_60 = 2476 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:26 (Pym 56, 4332). -/
def v2_61 : VerseOf .Hebrew := [
    [.Lamed, .Qof, .Het],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .He],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tsadi, .Dalet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Bet, .KafFinal],
    [.Lamed, .Ayin, .Dalet]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 56 ∧ verseTotal .Hebrew v2_61 = 4332 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:27 (Pym 74, 4622). -/
def v2_62 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Pe, .KafFinal],
    [.He, .Qof, .Shin, .He],
    [.He, .NunFinal],
    [.Bet, .Ayin, .Vav, .Dalet, .Nun, .Yod],
    [.Het, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav, .Yod]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 74 ∧ verseTotal .Hebrew v2_62 = 4622 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:28 (Pym 77, 4454). -/
def v2_63 : VerseOf .Hebrew := [
    [.He, .Qof, .He, .Yod, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Ayin, .Yod, .Dalet, .He],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 77 ∧ verseTotal .Hebrew v2_63 = 4454 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:29 (Pym 111, 10135). -/
def v2_64 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav, .Yod],
    [.Kaf, .Yod],
    [.He, .Shin, .Het, .Tav],
    [.Tav, .Shin, .Het, .Tav, .Vav, .NunFinal],
    [.Vav, .Samekh, .Resh, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .Kaf, .Ayin, .Yod, .Samekh, .Vav],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 111 ∧ verseTotal .Hebrew v2_64 = 10135 := ⟨rfl, rfl⟩

/-- Deuteronomy 31:30 (Pym 43, 3467). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 43 ∧ verseTotal .Hebrew v2_65 = 3467 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:1 (Pym 32, 2145). -/
def v2_66 : VerseOf .Hebrew := [
    [.He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Tav, .Shin, .Mem, .Ayin],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 32 ∧ verseTotal .Hebrew v2_66 = 2145 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:2 (Pym 49, 3751). -/
def v2_67 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Resh, .PeFinal],
    [.Kaf, .Mem, .Tet, .Resh],
    [.Lamed, .Qof, .Het, .Yod],
    [.Tav, .Zayin, .Lamed],
    [.Kaf, .Tet, .Lamed],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Kaf, .Shin, .Ayin, .Yod, .Resh, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Shin, .Alef],
    [.Vav, .Kaf, .Resh, .Bet, .Yod, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Ayin, .Shin, .Bet]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 49 ∧ verseTotal .Hebrew v2_67 = 3751 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:3 (Pym 25, 880). -/
def v2_68 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.He, .Bet, .Vav],
    [.Gimel, .Dalet, .Lamed],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 25 ∧ verseTotal .Hebrew v2_68 = 880 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:4 (Pym 50, 2764). -/
def v2_69 : VerseOf .Hebrew := [
    [.He, .Tsadi, .Vav, .Resh],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Pe, .Ayin, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Lamed],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Yod, .Shin, .Resh],
    [.He, .Vav, .Alef]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 50 ∧ verseTotal .Hebrew v2_69 = 2764 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:5 (Pym 27, 2595). -/
def v2_70 : VerseOf .Hebrew := [
    [.Shin, .Het, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Bet, .Nun, .Yod, .Vav],
    [.Mem, .Vav, .Mem, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Ayin, .Qof, .Shin],
    [.Vav, .Pe, .Tav, .Lamed, .Tav, .Lamed]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 27 ∧ verseTotal .Hebrew v2_70 = 2595 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:6 (Pym 51, 2060). -/
def v2_71 : VerseOf .Hebrew := [
    [.He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Tav, .Gimel, .Mem, .Lamed, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Nun, .Bet, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Het, .Kaf, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Qof, .Nun, .KafFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .KafFinal],
    [.Vav, .Yod, .Kaf, .Nun, .Nun, .KafFinal]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 51 ∧ verseTotal .Hebrew v2_71 = 2060 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:7 (Pym 51, 2986). -/
def v2_72 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Bet, .Yod, .Nun, .Vav],
    [.Shin, .Nun, .Vav, .Tav],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .KafFinal],
    [.Zayin, .Qof, .Nun, .Yod, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 51 ∧ verseTotal .Hebrew v2_72 = 2986 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:8 (Pym 51, 2444). -/
def v2_73 : VerseOf .Hebrew := [
    [.Bet, .He, .Nun, .Het, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .He, .Pe, .Resh, .Yod, .Dalet, .Vav],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Tsadi, .Bet],
    [.Gimel, .Bet, .Lamed, .Tav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 51 ∧ verseTotal .Hebrew v2_73 = 2444 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:9 (Pym 24, 1026). -/
def v2_74 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Lamed, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Het, .Bet, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .Vav]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 24 ∧ verseTotal .Hebrew v2_74 = 1026 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:10 (Pym 56, 2728). -/
def v2_75 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Tav, .He, .Vav],
    [.Yod, .Lamed, .Lamed],
    [.Yod, .Shin, .Mem, .NunFinal],
    [.Yod, .Samekh, .Bet, .Bet, .Nun, .He, .Vav],
    [.Yod, .Bet, .Vav, .Nun, .Nun, .He, .Vav],
    [.Yod, .Tsadi, .Resh, .Nun, .He, .Vav],
    [.Kaf, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Ayin, .Yod, .Nun, .Vav]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 56 ∧ verseTotal .Hebrew v2_75 = 2728 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:11 (Pym 49, 3392). -/
def v2_76 : VerseOf .Hebrew := [
    [.Kaf, .Nun, .Shin, .Resh],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Qof, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Vav, .Zayin, .Lamed, .Yod, .Vav],
    [.Yod, .Resh, .Het, .PeFinal],
    [.Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Yod, .Qof, .Het, .He, .Vav],
    [.Yod, .Shin, .Alef, .He, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Resh, .Tav, .Vav]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 49 ∧ verseTotal .Hebrew v2_76 = 3392 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:12 (Pym 24, 644). -/
def v2_77 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Bet, .Dalet, .Dalet],
    [.Yod, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Kaf, .Resh]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 24 ∧ verseTotal .Hebrew v2_77 = 644 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:13 (Pym 55, 4134). -/
def v2_78 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Kaf, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Tav, .Nun, .Vav, .Bet, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Vav, .Yod, .Nun, .Qof, .He, .Vav],
    [.Dalet, .Bet, .Shin],
    [.Mem, .Samekh, .Lamed, .Ayin],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Mem, .Het, .Lamed, .Mem, .Yod, .Shin],
    [.Tsadi, .Vav, .Resh]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 55 ∧ verseTotal .Hebrew v2_78 = 4134 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:14 (Pym 68, 4568). -/
def v2_79 : VerseOf .Hebrew := [
    [.Het, .Mem, .Alef, .Tav],
    [.Bet, .Qof, .Resh],
    [.Vav, .Het, .Lamed, .Bet],
    [.Tsadi, .Alef, .NunFinal],
    [.Ayin, .MemFinal],
    [.Het, .Lamed, .Bet],
    [.Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .Lamed, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Bet, .Shin, .NunFinal],
    [.Vav, .Ayin, .Tav, .Vav, .Dalet, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Het, .Lamed, .Bet],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav],
    [.Het, .Tet, .He],
    [.Vav, .Dalet, .MemFinal],
    [.Ayin, .Nun, .Bet],
    [.Tav, .Shin, .Tav, .He],
    [.Het, .Mem, .Resh]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 68 ∧ verseTotal .Hebrew v2_79 = 4568 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:15 (Pym 52, 4999). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .NunFinal],
    [.Yod, .Shin, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Bet, .Ayin, .Tet],
    [.Shin, .Mem, .Nun, .Tav],
    [.Ayin, .Bet, .Yod, .Tav],
    [.Kaf, .Shin, .Yod, .Tav],
    [.Vav, .Yod, .Tet, .Shin],
    [.Alef, .Lamed, .Vav, .He],
    [.Ayin, .Shin, .He, .Vav],
    [.Vav, .Yod, .Nun, .Bet, .Lamed],
    [.Tsadi, .Vav, .Resh],
    [.Yod, .Shin, .Ayin, .Tav, .Vav]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 52 ∧ verseTotal .Hebrew v2_80 = 4999 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:16 (Pym 24, 1492). -/
def v2_81 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Nun, .Alef, .He, .Vav],
    [.Bet, .Zayin, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .Kaf, .Ayin, .Yod, .Samekh, .He, .Vav]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 24 ∧ verseTotal .Hebrew v2_81 = 1492 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:17 (Pym 52, 2564). -/
def v2_82 : VerseOf .Hebrew := [
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Ayin, .Resh, .Vav, .MemFinal],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 52 ∧ verseTotal .Hebrew v2_82 = 2564 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:18 (Pym 22, 1963). -/
def v2_83 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .Resh],
    [.Yod, .Lamed, .Dalet, .KafFinal],
    [.Tav, .Shin, .Yod],
    [.Vav, .Tav, .Shin, .Kaf, .Het],
    [.Alef, .Lamed],
    [.Mem, .Het, .Lamed, .Lamed, .KafFinal]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 22 ∧ verseTotal .Hebrew v2_83 = 1963 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:19 (Pym 27, 1132). -/
def v2_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Nun, .Alef, .TsadiFinal],
    [.Mem, .Kaf, .Ayin, .Samekh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 27 ∧ verseTotal .Hebrew v2_84 = 1132 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:20 (Pym 53, 3530). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Samekh, .Tav, .Yod, .Resh, .He],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .MemFinal],
    [.Alef, .Resh, .Alef, .He],
    [.Mem, .He],
    [.Alef, .Het, .Resh, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Dalet, .Vav, .Resh],
    [.Tav, .He, .Pe, .Kaf, .Tav],
    [.He, .Mem, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .NunFinal],
    [.Bet, .MemFinal]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 53 ∧ verseTotal .Hebrew v2_85 = 3530 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:21 (Pym 54, 1352). -/
def v2_86 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.Qof, .Nun, .Alef, .Vav, .Nun, .Yod],
    [.Bet, .Lamed, .Alef],
    [.Alef, .Lamed],
    [.Kaf, .Ayin, .Samekh, .Vav, .Nun, .Yod],
    [.Bet, .He, .Bet, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Qof, .Nun, .Yod, .Alef, .MemFinal],
    [.Bet, .Lamed, .Alef],
    [.Ayin, .MemFinal],
    [.Bet, .Gimel, .Vav, .Yod],
    [.Nun, .Bet, .Lamed],
    [.Alef, .Kaf, .Ayin, .Yod, .Samekh, .MemFinal]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 54 ∧ verseTotal .Hebrew v2_86 = 1352 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:22 (Pym 55, 4316). -/
def v2_87 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Qof, .Dalet, .Het, .He],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Tav, .Yod, .Qof, .Dalet],
    [.Ayin, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Het, .Tav, .Yod, .Tav],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Bet, .Lamed, .He],
    [.Vav, .Tav, .Lamed, .He, .Tet],
    [.Mem, .Vav, .Samekh, .Dalet, .Yod],
    [.He, .Resh, .Yod, .MemFinal]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 55 ∧ verseTotal .Hebrew v2_87 = 4316 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:23 (Pym 22, 1184). -/
def v2_88 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .He],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Het, .Tsadi, .Yod],
    [.Alef, .Kaf, .Lamed, .He],
    [.Bet, .MemFinal]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 22 ∧ verseTotal .Hebrew v2_88 = 1184 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:24 (Pym 49, 3733). -/
def v2_89 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Vav, .Lamed, .Het, .Mem, .Yod],
    [.Resh, .Shin, .PeFinal],
    [.Vav, .Qof, .Tet, .Bet],
    [.Mem, .Resh, .Yod, .Resh, .Yod],
    [.Vav, .Shin, .NunFinal],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Lamed, .Het],
    [.Bet, .MemFinal],
    [.Ayin, .MemFinal],
    [.Het, .Mem, .Tav],
    [.Zayin, .Het, .Lamed, .Yod],
    [.Ayin, .Pe, .Resh]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 49 ∧ verseTotal .Hebrew v2_89 = 3733 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:25 (Pym 48, 3117). -/
def v2_90 : VerseOf .Hebrew := [
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Tav, .Shin, .Kaf, .Lamed],
    [.Het, .Resh, .Bet],
    [.Vav, .Mem, .Het, .Dalet, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Mem, .He],
    [.Gimel, .MemFinal],
    [.Bet, .Het, .Vav, .Resh],
    [.Gimel, .MemFinal],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Yod, .Vav, .Nun, .Qof],
    [.Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Yod, .Bet, .He]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 48 ∧ verseTotal .Hebrew v2_90 = 3117 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:26 (Pym 26, 2170). -/
def v2_91 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Pe, .Alef, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Bet, .Yod, .Tav, .He],
    [.Mem, .Alef, .Nun, .Vav, .Shin],
    [.Zayin, .Kaf, .Resh, .MemFinal]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 26 ∧ verseTotal .Hebrew v2_91 = 2170 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:27 (Pym 57, 2630). -/
def v2_92 : VerseOf .Hebrew := [
    [.Lamed, .Vav, .Lamed, .Yod],
    [.Kaf, .Ayin, .Samekh],
    [.Alef, .Vav, .Yod, .Bet],
    [.Alef, .Gimel, .Vav, .Resh],
    [.Pe, .NunFinal],
    [.Yod, .Nun, .Kaf, .Resh, .Vav],
    [.Tsadi, .Resh, .Yod, .Mem, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Resh, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Zayin, .Alef, .Tav]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 57 ∧ verseTotal .Hebrew v2_92 = 2630 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:28 (Pym 27, 1249). -/
def v2_93 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Ayin, .Tsadi, .Vav, .Tav],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 27 ∧ verseTotal .Hebrew v2_93 = 1249 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:29 (Pym 27, 1661). -/
def v2_94 : VerseOf .Hebrew := [
    [.Lamed, .Vav],
    [.Het, .Kaf, .Mem, .Vav],
    [.Yod, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Yod, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Het, .Resh, .Yod, .Tav, .MemFinal]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 27 ∧ verseTotal .Hebrew v2_94 = 1661 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:30 (Pym 53, 2293). -/
def v2_95 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Kaf, .He],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Dalet],
    [.Alef, .Lamed, .PeFinal],
    [.Vav, .Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Nun, .Yod, .Samekh, .Vav],
    [.Resh, .Bet, .Bet, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Tsadi, .Vav, .Resh, .MemFinal],
    [.Mem, .Kaf, .Resh, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Samekh, .Gimel, .Yod, .Resh, .MemFinal]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 53 ∧ verseTotal .Hebrew v2_95 = 2293 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:31 (Pym 27, 1054). -/
def v2_96 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Tsadi, .Vav, .Resh, .Nun, .Vav],
    [.Tsadi, .Vav, .Resh, .MemFinal],
    [.Vav, .Alef, .Yod, .Bet, .Yod, .Nun, .Vav],
    [.Pe, .Lamed, .Yod, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 27 ∧ verseTotal .Hebrew v2_96 = 1054 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:32 (Pym 47, 4058). -/
def v2_97 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Gimel, .Pe, .NunFinal],
    [.Samekh, .Dalet, .MemFinal],
    [.Gimel, .Pe, .Nun, .MemFinal],
    [.Vav, .Mem, .Shin, .Dalet, .Mem, .Tav],
    [.Ayin, .Mem, .Resh, .He],
    [.Ayin, .Nun, .Bet, .Mem, .Vav],
    [.Ayin, .Nun, .Bet, .Yod],
    [.Resh, .Vav, .Shin],
    [.Alef, .Shin, .Kaf, .Lamed, .Tav],
    [.Mem, .Resh, .Resh, .Tav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 47 ∧ verseTotal .Hebrew v2_97 = 4058 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:33 (Pym 25, 2423). -/
def v2_98 : VerseOf .Hebrew := [
    [.Het, .Mem, .Tav],
    [.Tav, .Nun, .Yod, .Nun, .MemFinal],
    [.Yod, .Yod, .Nun, .MemFinal],
    [.Vav, .Resh, .Alef, .Shin],
    [.Pe, .Tav, .Nun, .Yod, .MemFinal],
    [.Alef, .Kaf, .Zayin, .Resh]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 25 ∧ verseTotal .Hebrew v2_98 = 2423 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:34 (Pym 23, 1449). -/
def v2_99 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Vav, .Alef],
    [.Kaf, .Mem, .Samekh],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Tav, .MemFinal],
    [.Bet, .Alef, .Vav, .Tsadi, .Resh, .Tav, .Yod]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 23 ∧ verseTotal .Hebrew v2_99 = 1449 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:35 (Pym 43, 3547). -/
def v2_100 : VerseOf .Hebrew := [
    [.Lamed, .Yod],
    [.Nun, .Qof, .MemFinal],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Ayin, .Tav],
    [.Tav, .Mem, .Vav, .Tet],
    [.Resh, .Gimel, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Vav, .Het, .Shin],
    [.Ayin, .Tav, .Dalet, .Tav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 43 ∧ verseTotal .Hebrew v2_100 = 3547 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:36 (Pym 53, 2284). -/
def v2_101 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Yod, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Tav, .Nun, .Het, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Yod],
    [.Alef, .Zayin, .Lamed, .Tav],
    [.Yod, .Dalet],
    [.Vav, .Alef, .Pe, .Samekh],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Vav, .Ayin, .Zayin, .Vav, .Bet]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 53 ∧ verseTotal .Hebrew v2_101 = 2284 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:37 (Pym 21, 738). -/
def v2_102 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Yod],
    [.Alef, .Lamed, .He, .Yod, .Mem, .Vav],
    [.Tsadi, .Vav, .Resh],
    [.Het, .Samekh, .Yod, .Vav],
    [.Bet, .Vav]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 21 ∧ verseTotal .Hebrew v2_102 = 738 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:38 (Pym 53, 3022). -/
def v2_103 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Lamed, .Bet],
    [.Zayin, .Bet, .Het, .Yod, .Mem, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Yod, .Shin, .Tav, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Nun, .Samekh, .Yod, .Kaf, .MemFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Zayin, .Resh, .Kaf, .MemFinal],
    [.Yod, .He, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Tav, .Resh, .He]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 53 ∧ verseTotal .Hebrew v2_103 = 3022 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:39 (Pym 67, 2863). -/
def v2_104 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Ayin, .Tav, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Mem, .Yod, .Tav],
    [.Vav, .Alef, .Het, .Yod, .He],
    [.Mem, .Het, .Tsadi, .Tav, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Resh, .Pe, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 67 ∧ verseTotal .Hebrew v2_104 = 2863 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:40 (Pym 30, 1703). -/
def v2_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Shin, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Het, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 30 ∧ verseTotal .Hebrew v2_105 = 1703 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:41 (Pym 49, 3847). -/
def v2_106 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Nun, .Vav, .Tav, .Yod],
    [.Bet, .Resh, .Qof],
    [.Het, .Resh, .Bet, .Yod],
    [.Vav, .Tav, .Alef, .Het, .Zayin],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Shin, .Yod, .Bet],
    [.Nun, .Qof, .MemFinal],
    [.Lamed, .Tsadi, .Resh, .Yod],
    [.Vav, .Lamed, .Mem, .Shin, .Nun, .Alef, .Yod],
    [.Alef, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 49 ∧ verseTotal .Hebrew v2_106 = 3847 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:42 (Pym 47, 3693). -/
def v2_107 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Kaf, .Yod, .Resh],
    [.Het, .Tsadi, .Yod],
    [.Mem, .Dalet, .MemFinal],
    [.Vav, .Het, .Resh, .Bet, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Mem, .Dalet, .MemFinal],
    [.Het, .Lamed, .Lamed],
    [.Vav, .Shin, .Bet, .Yod, .He],
    [.Mem, .Resh, .Alef, .Shin],
    [.Pe, .Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 47 ∧ verseTotal .Hebrew v2_107 = 3693 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:43 (Pym 51, 2545). -/
def v2_108 : VerseOf .Hebrew := [
    [.He, .Resh, .Nun, .Yod, .Nun, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Dalet, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .Nun, .Qof, .MemFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Kaf, .Pe, .Resh],
    [.Alef, .Dalet, .Mem, .Tav, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 51 ∧ verseTotal .Hebrew v2_108 = 2545 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:44 (Pym 50, 2928). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 50 ∧ verseTotal .Hebrew v2_109 = 2928 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:45 (Pym 34, 2022). -/
def v2_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 34 ∧ verseTotal .Hebrew v2_110 = 2022 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:46 (Pym 85, 6585). -/
def v2_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Shin, .Yod, .Mem, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Ayin, .Yod, .Dalet],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tsadi, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 85 ∧ verseTotal .Hebrew v2_111 = 6585 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:47 (Pym 76, 5146). -/
def v2_112 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Qof],
    [.He, .Vav, .Alef],
    [.Mem, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Het, .Yod, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Tav, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 76 ∧ verseTotal .Hebrew v2_112 = 5146 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:48 (Pym 29, 1175). -/
def v2_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 29 ∧ verseTotal .Hebrew v2_113 = 1175 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:49 (Pym 80, 5596). -/
def v2_114 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Resh],
    [.Nun, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Het, .Zayin, .He]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 80 ∧ verseTotal .Hebrew v2_114 = 5596 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:50 (Pym 60, 4320). -/
def v2_115 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav],
    [.Bet, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Lamed, .He],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Mem, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .He, .Resh],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 60 ∧ verseTotal .Hebrew v2_115 = 4320 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:51 (Pym 69, 6642). -/
def v2_116 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Ayin, .Lamed, .Tav, .MemFinal],
    [.Bet, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 69 ∧ verseTotal .Hebrew v2_116 = 6642 := ⟨rfl, rfl⟩

/-- Deuteronomy 32:52 (Pym 50, 4243). -/
def v2_117 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 50 ∧ verseTotal .Hebrew v2_117 = 4243 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:1 (Pym 45, 3742). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .KafFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Vav, .Tav, .Vav]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 45 ∧ verseTotal .Hebrew v2_118 = 3742 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:2 (Pym 65, 4517). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Alef],
    [.Vav, .Zayin, .Resh, .Het],
    [.Mem, .Shin, .Ayin, .Yod, .Resh],
    [.Lamed, .Mem, .Vav],
    [.He, .Vav, .Pe, .Yod, .Ayin],
    [.Mem, .He, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Mem, .Resh, .Bet, .Bet, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Dalet, .Tav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 65 ∧ verseTotal .Hebrew v2_119 = 4517 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:3 (Pym 41, 2506). -/
def v2_120 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Het, .Bet, .Bet],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Qof, .Dalet, .Shin, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .MemFinal],
    [.Tav, .Kaf, .Vav],
    [.Lamed, .Resh, .Gimel, .Lamed, .KafFinal],
    [.Yod, .Shin, .Alef],
    [.Mem, .Dalet, .Bet, .Resh, .Tav, .Yod, .KafFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 41 ∧ verseTotal .Hebrew v2_120 = 2506 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:4 (Pym 26, 2411). -/
def v2_121 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .He],
    [.Tsadi, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Shin, .He],
    [.Mem, .Vav, .Resh, .Shin, .He],
    [.Qof, .He, .Lamed, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 26 ∧ verseTotal .Hebrew v2_121 = 2411 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:5 (Pym 37, 2742). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Shin, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .He, .Tav, .Alef, .Samekh, .PeFinal],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Het, .Dalet],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 37 ∧ verseTotal .Hebrew v2_122 = 2742 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:6 (Pym 26, 1641). -/
def v2_123 : VerseOf .Hebrew := [
    [.Yod, .Het, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Mem, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Tav, .Yod, .Vav],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 26 ∧ verseTotal .Hebrew v2_123 = 1641 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:7 (Pym 63, 3272). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Tav, .Bet, .Yod, .Alef, .Nun, .Vav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Resh, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Ayin, .Zayin, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .Vav],
    [.Tav, .He, .Yod, .He]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 63 ∧ verseTotal .Hebrew v2_124 = 3272 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:8 (Pym 54, 3643). -/
def v2_125 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Lamed, .Vav, .Yod],
    [.Alef, .Mem, .Resh],
    [.Tav, .Mem, .Yod, .KafFinal],
    [.Vav, .Alef, .Vav, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Het, .Samekh, .Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Samekh, .Yod, .Tav, .Vav],
    [.Bet, .Mem, .Samekh, .He],
    [.Tav, .Resh, .Yod, .Bet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Resh, .Yod, .Bet, .He]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 54 ∧ verseTotal .Hebrew v2_125 = 3643 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:9 (Pym 68, 4545). -/
def v2_126 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Kaf, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Resh, .Vav],
    [.Alef, .Mem, .Resh, .Tav, .KafFinal],
    [.Vav, .Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Yod, .Nun, .Tsadi, .Resh, .Vav]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 68 ∧ verseTotal .Hebrew v2_126 = 4545 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:10 (Pym 53, 3558). -/
def v2_127 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Resh, .Vav],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .KafFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Yod, .Mem, .Vav],
    [.Qof, .Tet, .Vav, .Resh, .He],
    [.Bet, .Alef, .Pe, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .KafFinal]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 53 ∧ verseTotal .Hebrew v2_127 = 3558 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:11 (Pym 50, 2762). -/
def v2_128 : VerseOf .Hebrew := [
    [.Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Pe, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Tav, .Resh, .Tsadi, .He],
    [.Mem, .Het, .TsadiFinal],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Qof, .Mem, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Nun, .Alef, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav, .NunFinal]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 50 ∧ verseTotal .Hebrew v2_128 = 2762 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:12 (Pym 55, 2381). -/
def v2_129 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .Dalet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Pe, .PeFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Kaf, .Tav, .Yod, .Pe, .Yod, .Vav],
    [.Shin, .Kaf, .NunFinal]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 55 ∧ verseTotal .Hebrew v2_129 = 2381 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:13 (Pym 46, 3971). -/
def v2_130 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Vav, .Samekh, .PeFinal],
    [.Alef, .Mem, .Resh],
    [.Mem, .Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Mem, .Gimel, .Dalet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Tet, .Lamed],
    [.Vav, .Mem, .Tav, .He, .Vav, .MemFinal],
    [.Resh, .Bet, .Tsadi, .Tav],
    [.Tav, .Het, .Tav]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 46 ∧ verseTotal .Hebrew v2_130 = 3971 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:14 (Pym 26, 2406). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Gimel, .Dalet],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Mem, .Mem, .Gimel, .Dalet],
    [.Gimel, .Resh, .Shin],
    [.Yod, .Resh, .Het, .Yod, .MemFinal]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 26 ∧ verseTotal .Hebrew v2_131 = 2406 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:15 (Pym 26, 1826). -/
def v2_132 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .Shin],
    [.He, .Resh, .Resh, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Mem, .Mem, .Gimel, .Dalet],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 26 ∧ verseTotal .Hebrew v2_132 = 1826 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:16 (Pym 53, 3350). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Mem, .Gimel, .Dalet],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Alef, .He],
    [.Vav, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Samekh, .Nun, .He],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Qof, .Dalet, .Qof, .Dalet],
    [.Nun, .Zayin, .Yod, .Resh],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 53 ∧ verseTotal .Hebrew v2_133 = 3350 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:17 (Pym 72, 4265). -/
def v2_134 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Vav, .Resh],
    [.Shin, .Vav, .Resh, .Vav],
    [.He, .Dalet, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Qof, .Resh, .Nun, .Yod],
    [.Resh, .Alef, .MemFinal],
    [.Qof, .Resh, .Nun, .Yod, .Vav],
    [.Bet, .He, .MemFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Nun, .Gimel, .Het],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Pe, .Samekh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .MemFinal],
    [.Resh, .Bet, .Bet, .Vav, .Tav],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .MemFinal],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Mem, .Nun, .Shin, .He]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 72 ∧ verseTotal .Hebrew v2_134 = 4265 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:18 (Pym 35, 2232). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Shin, .Mem, .Het],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Bet, .Alef, .He, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 35 ∧ verseTotal .Hebrew v2_135 = 2232 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:19 (Pym 53, 2643). -/
def v2_136 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Resh],
    [.Yod, .Qof, .Resh, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Yod, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Kaf, .Yod],
    [.Shin, .Pe, .Ayin],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Yod, .Nun, .Qof, .Vav],
    [.Vav, .Shin, .Pe, .Vav, .Nun, .Yod],
    [.Tet, .Mem, .Vav, .Nun, .Yod],
    [.Het, .Vav, .Lamed]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 53 ∧ verseTotal .Hebrew v2_136 = 2643 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:20 (Pym 40, 2079). -/
def v2_137 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Gimel, .Dalet],
    [.Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Mem, .Resh, .Het, .Yod, .Bet],
    [.Gimel, .Dalet],
    [.Kaf, .Lamed, .Bet, .Yod, .Alef],
    [.Shin, .Kaf, .NunFinal],
    [.Vav, .Tet, .Resh, .PeFinal],
    [.Zayin, .Resh, .Vav, .Ayin],
    [.Alef, .PeFinal],
    [.Qof, .Dalet, .Qof, .Dalet]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 40 ∧ verseTotal .Hebrew v2_137 = 2079 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:21 (Pym 62, 5651). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Het, .Lamed, .Qof, .Tav],
    [.Mem, .Het, .Qof, .Qof],
    [.Samekh, .Pe, .Vav, .NunFinal],
    [.Vav, .Yod, .Tav, .Alef],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 62 ∧ verseTotal .Hebrew v2_138 = 5651 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:22 (Pym 26, 1424). -/
def v2_139 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Dalet, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Dalet, .NunFinal],
    [.Gimel, .Vav, .Resh],
    [.Alef, .Resh, .Yod, .He],
    [.Yod, .Zayin, .Nun, .Qof],
    [.Mem, .NunFinal],
    [.He, .Bet, .Shin, .NunFinal]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 26 ∧ verseTotal .Hebrew v2_139 = 1424 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:23 (Pym 45, 3681). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Alef, .Mem, .Resh],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Resh, .Tsadi, .Vav, .NunFinal],
    [.Vav, .Mem, .Lamed, .Alef],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .MemFinal],
    [.Vav, .Dalet, .Resh, .Vav, .MemFinal],
    [.Yod, .Resh, .Shin, .He]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 45 ∧ verseTotal .Hebrew v2_140 = 3681 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:24 (Pym 43, 2683). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Mem, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod],
    [.Resh, .Tsadi, .Vav, .Yod],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Tet, .Bet, .Lamed],
    [.Bet, .Shin, .Mem, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Vav]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 43 ∧ verseTotal .Hebrew v2_141 = 2683 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:25 (Pym 25, 1356). -/
def v2_142 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Nun, .Het, .Shin, .Tav],
    [.Mem, .Nun, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Kaf, .Yod, .Mem, .Yod, .KafFinal],
    [.Dalet, .Bet, .Alef, .KafFinal]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 25 ∧ verseTotal .Hebrew v2_142 = 1356 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:26 (Pym 35, 2471). -/
def v2_143 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Alef, .Lamed],
    [.Yod, .Shin, .Resh, .Vav, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Zayin, .Resh, .KafFinal],
    [.Vav, .Bet, .Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Shin, .Het, .Qof, .Yod, .MemFinal]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 35 ∧ verseTotal .Hebrew v2_143 = 2471 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:27 (Pym 47, 3376). -/
def v2_144 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Nun, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Vav, .Mem, .Tav, .Het, .Tav],
    [.Zayin, .Resh, .Ayin, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Vav, .Yod, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Mem, .Dalet]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 47 ∧ verseTotal .Hebrew v2_144 = 3376 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:28 (Pym 50, 3411). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tet, .Het],
    [.Bet, .Dalet, .Dalet],
    [.Ayin, .Yod, .NunFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Alef, .PeFinal],
    [.Shin, .Mem, .Yod, .Vav],
    [.Yod, .Ayin, .Resh, .Pe, .Vav],
    [.Tet, .Lamed]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 50 ∧ verseTotal .Hebrew v2_145 = 3411 := ⟨rfl, rfl⟩

/-- Deuteronomy 33:29 (Pym 76, 5392). -/
def v2_146 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh, .Yod, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Ayin, .MemFinal],
    [.Nun, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Mem, .Gimel, .NunFinal],
    [.Ayin, .Zayin, .Resh, .KafFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Het, .Resh, .Bet],
    [.Gimel, .Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Yod, .Kaf, .Het, .Shin, .Vav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Vav, .Tav, .Yod, .Mem, .Vav],
    [.Tav, .Dalet, .Resh, .KafFinal]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 76 ∧ verseTotal .Hebrew v2_146 = 5392 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:1 (Pym 72, 4777). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Nun, .Bet, .Vav],
    [.Resh, .Alef, .Shin],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Ayin, .Dalet],
    [.Dalet, .NunFinal]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 72 ∧ verseTotal .Hebrew v2_147 = 4777 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:2 (Pym 50, 3634). -/
def v2_148 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 50 ∧ verseTotal .Hebrew v2_148 = 3634 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:3 (Pym 36, 3324). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Kaf, .Resh],
    [.Bet, .Qof, .Ayin, .Tav],
    [.Yod, .Resh, .Het, .Vav],
    [.Ayin, .Yod, .Resh],
    [.He, .Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Tsadi, .Ayin, .Resh]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 36 ∧ verseTotal .Hebrew v2_149 = 3324 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:4 (Pym 83, 6067). -/
def v2_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.He, .Resh, .Alef, .Yod, .Tav, .Yod, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Resh]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 83 ∧ verseTotal .Hebrew v2_150 = 6067 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:5 (Pym 32, 1801). -/
def v2_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Shin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 32 ∧ verseTotal .Hebrew v2_151 = 1801 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:6 (Pym 54, 3619). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Bet, .Gimel, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Qof, .Bet, .Resh, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 54 ∧ verseTotal .Hebrew v2_152 = 3619 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:7 (Pym 40, 2665). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .He, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Samekh],
    [.Lamed, .Het, .He]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 40 ∧ verseTotal .Hebrew v2_153 = 2665 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:8 (Pym 52, 3784). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Resh, .Bet, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Mem, .Vav],
    [.Yod, .Mem, .Yod],
    [.Bet, .Kaf, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Mem, .Shin, .He]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 52 ∧ verseTotal .Hebrew v2_154 = 3784 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:9 (Pym 78, 4823). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Resh, .Vav, .Het],
    [.Het, .Kaf, .Mem, .He],
    [.Kaf, .Yod],
    [.Samekh, .Mem, .KafFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 78 ∧ verseTotal .Hebrew v2_155 = 4823 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:10 (Pym 43, 2236). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Qof, .MemFinal],
    [.Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 43 ∧ verseTotal .Hebrew v2_156 = 2236 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:11 (Pym 63, 4775). -/
def v2_157 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.Vav, .He, .Mem, .Vav, .Pe, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 63 ∧ verseTotal .Hebrew v2_157 = 4775 := ⟨rfl, rfl⟩

/-- Deuteronomy 34:12 (Pym 47, 2598). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Yod, .Dalet],
    [.He, .Het, .Zayin, .Qof, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Vav, .Resh, .Alef],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Shin, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 47 ∧ verseTotal .Hebrew v2_158 = 2598 := ⟨rfl, rfl⟩
