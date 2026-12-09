/-!
# The Tapestry — Tanakh 16-Joel, part 1 of 1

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


/-- Joel 1:1 (Pym 26, 1400). -/
def v0_0 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Pe, .Tav, .Vav, .Alef, .Lamed]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 26 ∧ verseTotal .Hebrew v0_0 = 1400 := ⟨rfl, rfl⟩

/-- Joel 1:2 (Pym 58, 3332). -/
def v0_1 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Zayin, .Alef, .Tav],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Zayin, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Yod, .Tav, .He],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 58 ∧ verseTotal .Hebrew v0_1 = 3332 := ⟨rfl, rfl⟩

/-- Joel 1:3 (Pym 39, 1440). -/
def v0_2 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Samekh, .Pe, .Resh, .Vav],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Alef, .Het, .Resh]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 39 ∧ verseTotal .Hebrew v0_2 = 1440 := ⟨rfl, rfl⟩

/-- Joel 1:4 (Pym 47, 2879). -/
def v0_3 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Resh],
    [.He, .Gimel, .Zayin, .MemFinal],
    [.Alef, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Bet, .He],
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Alef, .Resh, .Bet, .He],
    [.Alef, .Kaf, .Lamed],
    [.He, .Yod, .Lamed, .Qof],
    [.Vav, .Yod, .Tav, .Resh],
    [.He, .Yod, .Lamed, .Qof],
    [.Alef, .Kaf, .Lamed],
    [.He, .Het, .Samekh, .Yod, .Lamed]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 47 ∧ verseTotal .Hebrew v0_3 = 2879 := ⟨rfl, rfl⟩

/-- Joel 1:5 (Pym 46, 2928). -/
def v0_4 : VerseOf .Hebrew := [
    [.He, .Qof, .Yod, .Tsadi, .Vav],
    [.Shin, .Kaf, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Vav],
    [.Vav, .He, .Yod, .Lamed, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Yod, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Samekh, .Yod, .Samekh],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Resh, .Tav],
    [.Mem, .Pe, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 46 ∧ verseTotal .Hebrew v0_4 = 2928 := ⟨rfl, rfl⟩

/-- Joel 1:6 (Pym 50, 3181). -/
def v0_5 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Gimel, .Vav, .Yod],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .Vav],
    [.Shin, .Nun, .Yod],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Mem, .Tav, .Lamed, .Ayin, .Vav, .Tav],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Lamed, .Vav]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 50 ∧ verseTotal .Hebrew v0_5 = 3181 := ⟨rfl, rfl⟩

/-- Joel 1:7 (Pym 46, 3813). -/
def v0_6 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Gimel, .Pe, .Nun, .Yod],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Tav, .Alef, .Nun, .Tav, .Yod],
    [.Lamed, .Qof, .Tsadi, .Pe, .He],
    [.Het, .Shin, .PeFinal],
    [.Het, .Shin, .Pe, .He],
    [.Vav, .He, .Shin, .Lamed, .Yod, .KafFinal],
    [.He, .Lamed, .Bet, .Yod, .Nun, .Vav],
    [.Shin, .Resh, .Yod, .Gimel, .Yod, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 46 ∧ verseTotal .Hebrew v0_6 = 3813 := ⟨rfl, rfl⟩

/-- Joel 1:8 (Pym 26, 2058). -/
def v0_7 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod],
    [.Kaf, .Bet, .Tav, .Vav, .Lamed, .He],
    [.Het, .Gimel, .Resh, .Tav],
    [.Shin, .Qof],
    [.Ayin, .Lamed],
    [.Bet, .Ayin, .Lamed],
    [.Nun, .Ayin, .Vav, .Resh, .Yod, .He]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 26 ∧ verseTotal .Hebrew v0_7 = 2058 := ⟨rfl, rfl⟩

/-- Joel 1:9 (Pym 39, 2487). -/
def v0_8 : VerseOf .Hebrew := [
    [.He, .Kaf, .Resh, .Tav],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Samekh, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Bet, .Lamed, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 39 ∧ verseTotal .Hebrew v0_8 = 2487 := ⟨rfl, rfl⟩

/-- Joel 1:10 (Pym 40, 2745). -/
def v0_9 : VerseOf .Hebrew := [
    [.Shin, .Dalet, .Dalet],
    [.Shin, .Dalet, .He],
    [.Alef, .Bet, .Lamed, .He],
    [.Alef, .Dalet, .Mem, .He],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Dalet, .Gimel, .NunFinal],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Alef, .Mem, .Lamed, .Lamed],
    [.Yod, .Tsadi, .He, .Resh]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 40 ∧ verseTotal .Hebrew v0_9 = 2745 := ⟨rfl, rfl⟩

/-- Joel 1:11 (Pym 45, 2544). -/
def v0_10 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Shin, .Vav],
    [.Alef, .Kaf, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Tet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Ayin, .Resh, .He],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Shin, .Dalet, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 45 ∧ verseTotal .Hebrew v0_10 = 2544 := ⟨rfl, rfl⟩

/-- Joel 1:12 (Pym 66, 4570). -/
def v0_11 : VerseOf .Hebrew := [
    [.He, .Gimel, .Pe, .NunFinal],
    [.He, .Vav, .Bet, .Yod, .Shin, .He],
    [.Vav, .He, .Tav, .Alef, .Nun, .He],
    [.Alef, .Mem, .Lamed, .Lamed, .He],
    [.Resh, .Mem, .Vav, .NunFinal],
    [.Gimel, .MemFinal],
    [.Tav, .Mem, .Resh],
    [.Vav, .Tav, .Pe, .Vav, .Het],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Yod, .Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Shin],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 66 ∧ verseTotal .Hebrew v0_11 = 4570 := ⟨rfl, rfl⟩

/-- Joel 1:13 (Pym 75, 4191). -/
def v0_12 : VerseOf .Hebrew := [
    [.Het, .Gimel, .Resh, .Vav],
    [.Vav, .Samekh, .Pe, .Dalet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .Qof, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Mem, .Nun, .Ayin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Samekh, .KafFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 75 ∧ verseTotal .Hebrew v0_12 = 4191 := ⟨rfl, rfl⟩

/-- Joel 1:14 (Pym 58, 3030). -/
def v0_13 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Ayin, .Tsadi, .Resh, .He],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 58 ∧ verseTotal .Hebrew v0_13 = 3030 := ⟨rfl, rfl⟩

/-- Joel 1:15 (Pym 32, 1220). -/
def v0_14 : VerseOf .Hebrew := [
    [.Alef, .He, .He],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Shin, .Dalet],
    [.Mem, .Shin, .Dalet, .Yod],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 32 ∧ verseTotal .Hebrew v0_14 = 1220 := ⟨rfl, rfl⟩

/-- Joel 1:16 (Pym 38, 1972). -/
def v0_15 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Alef, .Kaf, .Lamed],
    [.Nun, .Kaf, .Resh, .Tav],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Gimel, .Yod, .Lamed]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 38 ∧ verseTotal .Hebrew v0_15 = 1972 := ⟨rfl, rfl⟩

/-- Joel 1:17 (Pym 49, 5161). -/
def v0_16 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Shin, .Vav],
    [.Pe, .Resh, .Dalet, .Vav, .Tav],
    [.Tav, .Het, .Tav],
    [.Mem, .Gimel, .Resh, .Pe, .Tav, .Yod, .He, .MemFinal],
    [.Nun, .Shin, .Mem, .Vav],
    [.Alef, .Tsadi, .Resh, .Vav, .Tav],
    [.Nun, .He, .Resh, .Samekh, .Vav],
    [.Mem, .Mem, .Gimel, .Resh, .Vav, .Tav],
    [.Kaf, .Yod],
    [.He, .Bet, .Yod, .Shin],
    [.Dalet, .Gimel, .NunFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 49 ∧ verseTotal .Hebrew v0_16 = 5161 := ⟨rfl, rfl⟩

/-- Joel 1:18 (Pym 49, 2226). -/
def v0_17 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Nun, .Alef, .Nun, .Het, .He],
    [.Bet, .He, .Mem, .He],
    [.Nun, .Bet, .Kaf, .Vav],
    [.Ayin, .Dalet, .Resh, .Yod],
    [.Bet, .Qof, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Resh, .Ayin, .He],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .MemFinal],
    [.Ayin, .Dalet, .Resh, .Yod],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Nun, .Alef, .Shin, .Mem, .Vav]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 49 ∧ verseTotal .Hebrew v0_17 = 2226 := ⟨rfl, rfl⟩

/-- Joel 1:19 (Pym 46, 2110). -/
def v0_18 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Qof, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.Nun, .Alef, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .He, .Bet, .He],
    [.Lamed, .He, .Tet, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 46 ∧ verseTotal .Hebrew v0_18 = 2110 := ⟨rfl, rfl⟩

/-- Joel 1:20 (Pym 49, 3255). -/
def v0_19 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Shin, .Dalet, .He],
    [.Tav, .Ayin, .Resh, .Vav, .Gimel],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Shin, .Vav],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.Nun, .Alef, .Vav, .Tav],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 49 ∧ verseTotal .Hebrew v0_19 = 3255 := ⟨rfl, rfl⟩

/-- Joel 2:1 (Pym 58, 3585). -/
def v0_20 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .He, .Resh, .Yod, .Ayin, .Vav],
    [.Bet, .He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 58 ∧ verseTotal .Hebrew v0_20 = 3585 := ⟨rfl, rfl⟩

/-- Joel 2:2 (Pym 86, 4801). -/
def v0_21 : VerseOf .Hebrew := [
    [.Yod, .Vav, .MemFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Alef, .Pe, .Lamed, .He],
    [.Yod, .Vav, .MemFinal],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Ayin, .Resh, .Pe, .Lamed],
    [.Kaf, .Shin, .Het, .Resh],
    [.Pe, .Resh, .Shin],
    [.Ayin, .Lamed],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Vav, .Ayin, .Tsadi, .Vav, .MemFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Dalet],
    [.Shin, .Nun, .Yod],
    [.Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 86 ∧ verseTotal .Hebrew v0_21 = 4801 := ⟨rfl, rfl⟩

/-- Joel 2:3 (Pym 70, 3451). -/
def v0_22 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .Shin],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Tav, .Lamed, .He, .Tet],
    [.Lamed, .He, .Bet, .He],
    [.Kaf, .Gimel, .NunFinal],
    [.Ayin, .Dalet, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Vav]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 70 ∧ verseTotal .Hebrew v0_22 = 3451 := ⟨rfl, rfl⟩

/-- Joel 2:4 (Pym 30, 1782). -/
def v0_23 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .Resh, .Alef, .He],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Vav, .Kaf, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Resh, .Vav, .Tsadi, .Vav, .NunFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 30 ∧ verseTotal .Hebrew v0_23 = 1782 := ⟨rfl, rfl⟩

/-- Joel 2:5 (Pym 58, 3770). -/
def v0_24 : VerseOf .Hebrew := [
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Mem, .Resh, .Kaf, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Qof, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Qof, .Vav, .Lamed],
    [.Lamed, .He, .Bet],
    [.Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.Qof, .Shin],
    [.Kaf, .Ayin, .MemFinal],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Ayin, .Resh, .Vav, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 58 ∧ verseTotal .Hebrew v0_24 = 3770 := ⟨rfl, rfl⟩

/-- Joel 2:6 (Pym 29, 1325). -/
def v0_25 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Bet, .Tsadi, .Vav],
    [.Pe, .Alef, .Resh, .Vav, .Resh]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 29 ∧ verseTotal .Hebrew v0_25 = 1325 := ⟨rfl, rfl⟩

/-- Joel 2:7 (Pym 60, 2830). -/
def v0_26 : VerseOf .Hebrew := [
    [.Kaf, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Kaf, .Alef, .Nun, .Shin, .Yod],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Het, .Vav, .Mem, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Tet, .Vav, .NunFinal],
    [.Alef, .Resh, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 60 ∧ verseTotal .Hebrew v0_26 = 2830 := ⟨rfl, rfl⟩

/-- Joel 2:8 (Pym 49, 2170). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Het, .Qof, .Vav, .NunFinal],
    [.Gimel, .Bet, .Resh],
    [.Bet, .Mem, .Samekh, .Lamed, .Tav, .Vav],
    [.Yod, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.He, .Shin, .Lamed, .Het],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Tsadi, .Ayin, .Vav]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 49 ∧ verseTotal .Hebrew v0_27 = 2170 := ⟨rfl, rfl⟩

/-- Joel 2:9 (Pym 45, 2004). -/
def v0_28 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Yod, .Resh],
    [.Yod, .Shin, .Qof, .Vav],
    [.Bet, .Het, .Vav, .Mem, .He],
    [.Yod, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Bet, .Bet, .Tav, .Yod, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .Nun, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Gimel, .Nun, .Bet]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 45 ∧ verseTotal .Hebrew v0_28 = 2004 := ⟨rfl, rfl⟩

/-- Joel 2:10 (Pym 46, 3171). -/
def v0_29 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Resh, .Gimel, .Zayin, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Resh, .Ayin, .Shin, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Resh, .Het],
    [.Qof, .Dalet, .Resh, .Vav],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Nun, .Gimel, .He, .MemFinal]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 46 ∧ verseTotal .Hebrew v0_29 = 3171 := ⟨rfl, rfl⟩

/-- Joel 2:11 (Pym 75, 2752). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Het, .Yod, .Lamed, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Het, .Nun, .He, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Vav, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Mem, .Yod],
    [.Yod, .Kaf, .Yod, .Lamed, .Nun, .Vav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 75 ∧ verseTotal .Hebrew v0_30 = 2752 := ⟨rfl, rfl⟩

/-- Joel 2:12 (Pym 43, 1555). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Vav],
    [.Ayin, .Dalet, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Bet, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Bet, .Bet, .Kaf, .Yod],
    [.Vav, .Bet, .Mem, .Samekh, .Pe, .Dalet]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 43 ∧ verseTotal .Hebrew v0_31 = 1555 := ⟨rfl, rfl⟩

/-- Joel 2:13 (Pym 73, 2607). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Ayin, .Vav],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Gimel, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Het, .Vav, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Resh, .KafFinal],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Vav, .Resh, .Bet],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Nun, .Het, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh, .Ayin, .He]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 73 ∧ verseTotal .Hebrew v0_32 = 2607 := ⟨rfl, rfl⟩

/-- Joel 2:14 (Pym 48, 1937). -/
def v0_33 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Vav, .Dalet, .Ayin],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Nun, .Het, .MemFinal],
    [.Vav, .He, .Shin, .Alef, .Yod, .Resh],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Bet, .Resh, .Kaf, .He],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Nun, .Samekh, .KafFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 48 ∧ verseTotal .Hebrew v0_33 = 1937 := ⟨rfl, rfl⟩

/-- Joel 2:15 (Pym 28, 2538). -/
def v0_34 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Ayin, .Vav],
    [.Shin, .Vav, .Pe, .Resh],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Qof, .Resh, .Alef, .Vav],
    [.Ayin, .Tsadi, .Resh, .He]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 28 ∧ verseTotal .Hebrew v0_34 = 2538 := ⟨rfl, rfl⟩

/-- Joel 2:16 (Pym 61, 3481). -/
def v0_35 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Qof, .He, .Lamed],
    [.Qof, .Bet, .Tsadi, .Vav],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Ayin, .Vav, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Qof, .Yod],
    [.Shin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Het, .Dalet, .Resh, .Vav],
    [.Vav, .Kaf, .Lamed, .He],
    [.Mem, .Het, .Pe, .Tav, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 61 ∧ verseTotal .Hebrew v0_35 = 3481 := ⟨rfl, rfl⟩

/-- Joel 2:17 (Pym 100, 4799). -/
def v0_36 : VerseOf .Hebrew := [
    [.Bet, .Yod, .NunFinal],
    [.He, .Alef, .Vav, .Lamed, .MemFinal],
    [.Vav, .Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Yod, .Bet, .Kaf, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Het, .Vav, .Samekh, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Bet, .MemFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Bet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 100 ∧ verseTotal .Hebrew v0_36 = 4799 := ⟨rfl, rfl⟩

/-- Joel 2:18 (Pym 24, 830). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 24 ∧ verseTotal .Hebrew v0_37 = 830 := ⟨rfl, rfl⟩

/-- Joel 2:19 (Pym 77, 5422). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Gimel, .NunFinal],
    [.Vav, .He, .Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .He, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Shin, .Bet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Resh, .Pe, .He],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 77 ∧ verseTotal .Hebrew v0_38 = 5422 := ⟨rfl, rfl⟩

/-- Joel 2:20 (Pym 101, 6152). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Pe, .Vav, .Nun, .Yod],
    [.Alef, .Resh, .Het, .Yod, .Qof],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Dalet, .Het, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Yod, .He],
    [.Vav, .Shin, .Mem, .Mem, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Qof, .Dalet, .Mem, .Nun, .Yod],
    [.Vav, .Samekh, .Pe, .Vav],
    [.Alef, .Lamed],
    [.He, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.Bet, .Alef, .Shin, .Vav],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Tsadi, .Het, .Nun, .Tav, .Vav],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 101 ∧ verseTotal .Hebrew v0_39 = 6152 := ⟨rfl, rfl⟩

/-- Joel 2:21 (Pym 36, 2033). -/
def v0_40 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Alef, .Dalet, .Mem, .He],
    [.Gimel, .Yod, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Het, .Yod],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 36 ∧ verseTotal .Hebrew v0_40 = 2033 := ⟨rfl, rfl⟩

/-- Joel 2:22 (Pym 56, 4485). -/
def v0_41 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Shin, .Alef, .Vav],
    [.Nun, .Alef, .Vav, .Tav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .TsadiFinal],
    [.Nun, .Shin, .Alef],
    [.Pe, .Resh, .Yod, .Vav],
    [.Tav, .Alef, .Nun, .He],
    [.Vav, .Gimel, .Pe, .NunFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Yod, .Lamed, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 56 ∧ verseTotal .Hebrew v0_41 = 4485 := ⟨rfl, rfl⟩

/-- Joel 2:23 (Pym 75, 4224). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Gimel, .Yod, .Lamed, .Vav],
    [.Vav, .Shin, .Mem, .Het, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .Resh, .He],
    [.Lamed, .Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Yod, .Vav, .Resh, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Shin, .MemFinal],
    [.Mem, .Vav, .Resh, .He],
    [.Vav, .Mem, .Lamed, .Qof, .Vav, .Shin],
    [.Bet, .Resh, .Alef, .Shin, .Vav, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 75 ∧ verseTotal .Hebrew v0_42 = 4224 := ⟨rfl, rfl⟩

/-- Joel 2:24 (Pym 35, 2770). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.He, .Gimel, .Resh, .Nun, .Vav, .Tav],
    [.Bet, .Resh],
    [.Vav, .He, .Shin, .Yod, .Qof, .Vav],
    [.He, .Yod, .Qof, .Bet, .Yod, .MemFinal],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Tsadi, .He, .Resh]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 35 ∧ verseTotal .Hebrew v0_43 = 2770 := ⟨rfl, rfl⟩

/-- Joel 2:25 (Pym 62, 4189). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Mem, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Bet, .He],
    [.He, .Yod, .Lamed, .Qof],
    [.Vav, .He, .Het, .Samekh, .Yod, .Lamed],
    [.Vav, .He, .Gimel, .Zayin, .MemFinal],
    [.Het, .Yod, .Lamed, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 62 ∧ verseTotal .Hebrew v0_44 = 4189 := ⟨rfl, rfl⟩

/-- Joel 2:26 (Pym 66, 4175). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Kaf, .Vav, .Lamed],
    [.Vav, .Shin, .Bet, .Vav, .Ayin],
    [.Vav, .He, .Lamed, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Lamed, .He, .Pe, .Lamed, .Yod, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 66 ∧ verseTotal .Hebrew v0_45 = 4175 := ⟨rfl, rfl⟩

/-- Joel 2:27 (Pym 56, 2463). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Shin, .Vav],
    [.Ayin, .Mem, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 56 ∧ verseTotal .Hebrew v0_46 = 2463 := ⟨rfl, rfl⟩

/-- Joel 3:1 (Pym 80, 4559). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Pe, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Vav, .Nun, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Het, .Lamed, .Mem, .Vav, .Tav],
    [.Yod, .Het, .Lamed, .Mem, .Vav, .NunFinal],
    [.Bet, .Het, .Vav, .Resh, .Yod, .Kaf, .MemFinal],
    [.Het, .Zayin, .Yod, .Nun, .Vav, .Tav],
    [.Yod, .Resh, .Alef, .Vav]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 80 ∧ verseTotal .Hebrew v0_47 = 4559 := ⟨rfl, rfl⟩

/-- Joel 3:2 (Pym 40, 2374). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Alef, .Shin, .Pe, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Resh, .Vav, .Het, .Yod]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 40 ∧ verseTotal .Hebrew v0_48 = 2374 := ⟨rfl, rfl⟩

/-- Joel 3:3 (Pym 36, 3966). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Mem, .Vav, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Dalet, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Vav, .Tav, .Yod, .Mem, .Resh, .Vav, .Tav],
    [.Ayin, .Shin, .NunFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 36 ∧ verseTotal .Hebrew v0_49 = 3966 := ⟨rfl, rfl⟩

/-- Joel 3:4 (Pym 45, 1998). -/
def v0_50 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Shin],
    [.Yod, .He, .Pe, .KafFinal],
    [.Lamed, .Het, .Shin, .KafFinal],
    [.Vav, .He, .Yod, .Resh, .Het],
    [.Lamed, .Dalet, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Vav, .Alef],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 45 ∧ verseTotal .Hebrew v0_50 = 1998 := ⟨rfl, rfl⟩

/-- Joel 3:5 (Pym 79, 5074). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Mem, .Lamed, .Tet],
    [.Kaf, .Yod],
    [.Bet, .He, .Resh],
    [.Tsadi, .Yod, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Pe, .Lamed, .Yod, .Tet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Shin, .Resh, .Yod, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Resh, .Alef]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 79 ∧ verseTotal .Hebrew v0_51 = 5074 := ⟨rfl, rfl⟩

/-- Joel 4:1 (Pym 47, 3287). -/
def v0_52 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .Mem, .He],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 47 ∧ verseTotal .Hebrew v0_52 = 3287 := ⟨rfl, rfl⟩

/-- Joel 4:2 (Pym 85, 6762). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Bet, .Tsadi, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Dalet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Qof],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Vav, .Nun, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Ayin, .Mem, .MemFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Pe, .Zayin, .Resh, .Vav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Het, .Lamed, .Qof, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 85 ∧ verseTotal .Hebrew v0_53 = 6762 := ⟨rfl, rfl⟩

/-- Joel 4:3 (Pym 46, 2127). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Dalet, .Vav],
    [.Gimel, .Vav, .Resh, .Lamed],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Bet, .Zayin, .Vav, .Nun, .He],
    [.Vav, .He, .Yod, .Lamed, .Dalet, .He],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Bet, .Yod, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Tav, .Vav]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 46 ∧ verseTotal .Hebrew v0_54 = 2127 := ⟨rfl, rfl⟩

/-- Joel 4:4 (Pym 83, 5581). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Tsadi, .Resh],
    [.Vav, .Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Pe, .Lamed, .Shin, .Tav],
    [.He, .Gimel, .Mem, .Vav, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Qof, .Lamed],
    [.Mem, .He, .Resh, .He],
    [.Alef, .Shin, .Yod, .Bet],
    [.Gimel, .Mem, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 83 ∧ verseTotal .Hebrew v0_55 = 5581 := ⟨rfl, rfl⟩

/-- Joel 4:5 (Pym 41, 2066). -/
def v0_56 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Kaf, .Samekh, .Pe, .Yod],
    [.Vav, .Zayin, .He, .Bet, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Vav, .Mem, .Het, .Mem, .Dalet, .Yod],
    [.He, .Tet, .Bet, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Tav, .MemFinal],
    [.Lamed, .He, .Yod, .Kaf, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 41 ∧ verseTotal .Hebrew v0_56 = 2066 := ⟨rfl, rfl⟩

/-- Joel 4:6 (Pym 52, 2439). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.He, .Yod, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Het, .Yod, .Qof, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 52 ∧ verseTotal .Hebrew v0_57 = 2439 := ⟨rfl, rfl⟩

/-- Joel 4:7 (Pym 47, 4162). -/
def v0_58 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Ayin, .Yod, .Resh, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Gimel, .Mem, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Resh, .Alef, .Shin, .Kaf, .MemFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 47 ∧ verseTotal .Hebrew v0_58 = 4162 := ⟨rfl, rfl⟩

/-- Joel 4:8 (Pym 64, 3563). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Kaf, .Resh, .Vav, .MemFinal],
    [.Lamed, .Shin, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Resh, .Het, .Vav, .Qof],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 64 ∧ verseTotal .Hebrew v0_59 = 3563 := ⟨rfl, rfl⟩

/-- Joel 4:9 (Pym 53, 2840). -/
def v0_60 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Vav],
    [.Zayin, .Alef, .Tav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Qof, .Dalet, .Shin, .Vav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Ayin, .Yod, .Resh, .Vav],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Yod, .Gimel, .Shin, .Vav],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 53 ∧ verseTotal .Hebrew v0_60 = 2840 := ⟨rfl, rfl⟩

/-- Joel 4:10 (Pym 44, 3500). -/
def v0_61 : VerseOf .Hebrew := [
    [.Kaf, .Tav, .Vav],
    [.Alef, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Vav, .Mem, .Zayin, .Mem, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.He, .Het, .Lamed, .Shin],
    [.Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Alef, .Nun, .Yod]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 44 ∧ verseTotal .Hebrew v0_61 = 3500 := ⟨rfl, rfl⟩

/-- Joel 4:11 (Pym 43, 1954). -/
def v0_62 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Shin, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Shin, .Mem, .He],
    [.He, .Nun, .Het, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .KafFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 43 ∧ verseTotal .Hebrew v0_62 = 1954 := ⟨rfl, rfl⟩

/-- Joel 4:12 (Pym 51, 2850). -/
def v0_63 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Vav, .Resh, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Qof],
    [.Yod, .He, .Vav, .Shin, .Pe, .Tet],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Alef, .Shin, .Bet],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 51 ∧ verseTotal .Hebrew v0_63 = 2850 := ⟨rfl, rfl⟩

/-- Joel 4:13 (Pym 50, 3442). -/
def v0_64 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het, .Vav],
    [.Mem, .Gimel, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Shin, .Lamed],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Bet, .Alef, .Vav],
    [.Resh, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .He],
    [.Gimel, .Tav],
    [.He, .Shin, .Yod, .Qof, .Vav],
    [.He, .Yod, .Qof, .Bet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Resh, .Bet, .He],
    [.Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 50 ∧ verseTotal .Hebrew v0_64 = 3442 := ⟨rfl, rfl⟩

/-- Joel 4:14 (Pym 43, 1764). -/
def v0_65 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.He, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Het, .Resh, .Vav, .TsadiFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Qof],
    [.He, .Het, .Resh, .Vav, .TsadiFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 43 ∧ verseTotal .Hebrew v0_65 = 1764 := ⟨rfl, rfl⟩

/-- Joel 4:15 (Pym 26, 1523). -/
def v0_66 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Shin],
    [.Vav, .Yod, .Resh, .Het],
    [.Qof, .Dalet, .Resh, .Vav],
    [.Vav, .Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Nun, .Gimel, .He, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 26 ∧ verseTotal .Hebrew v0_66 = 1523 := ⟨rfl, rfl⟩

/-- Joel 4:16 (Pym 69, 4098). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Yod, .Vav, .NunFinal],
    [.Yod, .Shin, .Alef, .Gimel],
    [.Vav, .Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Vav, .Resh, .Ayin, .Shin, .Vav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Mem, .Het, .Samekh, .He],
    [.Lamed, .Ayin, .Mem, .Vav],
    [.Vav, .Mem, .Ayin, .Vav, .Zayin],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 69 ∧ verseTotal .Hebrew v0_67 = 4098 := ⟨rfl, rfl⟩

/-- Joel 4:17 (Pym 66, 3985). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal],
    [.He, .Resh],
    [.Qof, .Dalet, .Shin, .Yod],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Zayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 66 ∧ verseTotal .Hebrew v0_68 = 3985 := ⟨rfl, rfl⟩

/-- Joel 4:18 (Pym 91, 4170). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Tet, .Pe, .Vav],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Ayin, .Samekh, .Yod, .Samekh],
    [.Vav, .He, .Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Tav, .Lamed, .Kaf, .Nun, .He],
    [.Het, .Lamed, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Pe, .Yod, .Qof, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Ayin, .Yod, .NunFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .He, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.Nun, .Het, .Lamed],
    [.He, .Shin, .Tet, .Yod, .MemFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 91 ∧ verseTotal .Hebrew v0_69 = 4170 := ⟨rfl, rfl⟩

/-- Joel 4:19 (Pym 62, 4038). -/
def v0_70 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Mem, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Het, .Mem, .Samekh],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Pe, .Kaf, .Vav],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod, .Alef],
    [.Bet, .Alef, .Resh, .Tsadi, .MemFinal]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 62 ∧ verseTotal .Hebrew v0_70 = 4038 := ⟨rfl, rfl⟩

/-- Joel 4:20 (Pym 29, 1962). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Shin, .Bet],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Vav, .Resh],
    [.Vav, .Dalet, .Vav, .Resh]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 29 ∧ verseTotal .Hebrew v0_71 = 1962 := ⟨rfl, rfl⟩

/-- Joel 4:21 (Pym 29, 1821). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Yod, .Tav, .Yod],
    [.Dalet, .Mem, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Tsadi, .Yod, .Vav, .NunFinal]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 29 ∧ verseTotal .Hebrew v0_72 = 1821 := ⟨rfl, rfl⟩
