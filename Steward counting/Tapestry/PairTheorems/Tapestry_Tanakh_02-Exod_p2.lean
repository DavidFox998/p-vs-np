/-!
# The Tapestry — Tanakh 02-Exod, part 2 of 4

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


/-- Exodus 15:13 (Pym 34, 2219). -/
def v1_0 : VerseOf .Hebrew := [
    [.Nun, .Het, .Yod, .Tav],
    [.Bet, .Het, .Samekh, .Dalet, .KafFinal],
    [.Ayin, .MemFinal],
    [.Zayin, .Vav],
    [.Gimel, .Alef, .Lamed, .Tav],
    [.Nun, .He, .Lamed, .Tav],
    [.Bet, .Ayin, .Zayin, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Vav, .He],
    [.Qof, .Dalet, .Shin, .KafFinal]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 34 ∧ verseTotal .Hebrew v1_0 = 2219 := ⟨rfl, rfl⟩

/-- Exodus 15:14 (Pym 28, 2048). -/
def v1_1 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Gimel, .Zayin, .Vav, .NunFinal],
    [.Het, .Yod, .Lamed],
    [.Alef, .Het, .Zayin],
    [.Yod, .Shin, .Bet, .Yod],
    [.Pe, .Lamed, .Shin, .Tav]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 28 ∧ verseTotal .Hebrew v1_1 = 2048 := ⟨rfl, rfl⟩

/-- Exodus 15:15 (Pym 47, 1386). -/
def v1_2 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Nun, .Bet, .He, .Lamed, .Vav],
    [.Alef, .Lamed, .Vav, .Pe, .Yod],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Alef, .Yod, .Lamed, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Yod, .Alef, .Het, .Zayin, .Mem, .Vav],
    [.Resh, .Ayin, .Dalet],
    [.Nun, .Mem, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 47 ∧ verseTotal .Hebrew v1_2 = 1386 := ⟨rfl, rfl⟩

/-- Exodus 15:16 (Pym 61, 3245). -/
def v1_3 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Mem, .Tav, .He],
    [.Vav, .Pe, .Het, .Dalet],
    [.Bet, .Gimel, .Dalet, .Lamed],
    [.Zayin, .Resh, .Vav, .Ayin, .KafFinal],
    [.Yod, .Dalet, .Mem, .Vav],
    [.Kaf, .Alef, .Bet, .NunFinal],
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Zayin, .Vav],
    [.Qof, .Nun, .Yod, .Tav]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 61 ∧ verseTotal .Hebrew v1_3 = 3245 := ⟨rfl, rfl⟩

/-- Exodus 15:17 (Pym 53, 3854). -/
def v1_4 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Alef, .Mem, .Vav],
    [.Vav, .Tav, .Tet, .Ayin, .Mem, .Vav],
    [.Bet, .He, .Resh],
    [.Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Mem, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Shin, .Bet, .Tav, .KafFinal],
    [.Pe, .Ayin, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Vav, .Nun, .Nun, .Vav],
    [.Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 53 ∧ verseTotal .Hebrew v1_4 = 3854 := ⟨rfl, rfl⟩

/-- Exodus 15:18 (Pym 15, 376). -/
def v1_5 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Dalet]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 15 ∧ verseTotal .Hebrew v1_5 = 376 := ⟨rfl, rfl⟩

/-- Exodus 15:19 (Pym 70, 3867). -/
def v1_6 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Samekh, .Vav, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 70 ∧ verseTotal .Hebrew v1_6 = 3867 := ⟨rfl, rfl⟩

/-- Exodus 15:20 (Pym 59, 4699). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Bet, .Yod, .Alef, .He],
    [.Alef, .Het, .Vav, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Tav, .PeFinal],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Tav, .Tsadi, .Alef, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He],
    [.Bet, .Tav, .Pe, .Yod, .MemFinal],
    [.Vav, .Bet, .Mem, .Het, .Lamed, .Tav]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 59 ∧ verseTotal .Hebrew v1_7 = 4699 := ⟨rfl, rfl⟩

/-- Exodus 15:21 (Pym 42, 2168). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .He],
    [.Gimel, .Alef, .He],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet, .Vav],
    [.Resh, .Mem, .He],
    [.Bet, .Yod, .MemFinal]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 42 ∧ verseTotal .Hebrew v1_8 = 2168 := ⟨rfl, rfl⟩

/-- Exodus 15:22 (Pym 62, 4279). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Vav, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 62 ∧ verseTotal .Hebrew v1_9 = 4279 := ⟨rfl, rfl⟩

/-- Exodus 15:23 (Pym 48, 3704). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Resh, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Shin, .Tav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Mem, .Resh, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Mem, .Resh, .He]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 48 ∧ verseTotal .Hebrew v1_10 = 3704 := ⟨rfl, rfl⟩

/-- Exodus 15:24 (Pym 23, 1733). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Nun, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Nun, .Shin, .Tav, .He]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 23 ∧ verseTotal .Hebrew v1_11 = 1733 := ⟨rfl, rfl⟩

/-- Exodus 15:25 (Pym 64, 3627). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Vav, .Resh, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav, .Qof, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Vav],
    [.Het, .Qof],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Shin, .MemFinal],
    [.Nun, .Samekh, .He, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 64 ∧ verseTotal .Hebrew v1_12 = 3627 := ⟨rfl, rfl⟩

/-- Exodus 15:26 (Pym 110, 8098). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .He, .Alef, .Zayin, .Nun, .Tav],
    [.Lamed, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Qof, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Pe, .Alef, .KafFinal]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 110 ∧ verseTotal .Hebrew v1_13 = 8098 := ⟨rfl, rfl⟩

/-- Exodus 15:27 (Pym 52, 4135). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Yod, .Lamed, .Mem, .He],
    [.Vav, .Shin, .MemFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Yod, .Nun, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Tav, .Mem, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 52 ∧ verseTotal .Hebrew v1_14 = 4135 := ⟨rfl, rfl⟩

/-- Exodus 16:1 (Pym 88, 5624). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Shin, .Nun, .Yod],
    [.Lamed, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 88 ∧ verseTotal .Hebrew v1_15 = 5624 := ⟨rfl, rfl⟩

/-- Exodus 16:2 (Pym 36, 2294). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 36 ∧ verseTotal .Hebrew v1_16 = 2294 := ⟨rfl, rfl⟩

/-- Exodus 16:3 (Pym 114, 7590). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Mem, .Vav, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Bet, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Samekh, .Yod, .Resh],
    [.He, .Bet, .Shin, .Resh],
    [.Bet, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Kaf, .Yod],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Qof, .He, .Lamed],
    [.He, .Zayin, .He],
    [.Bet, .Resh, .Ayin, .Bet]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 114 ∧ verseTotal .Hebrew v1_17 = 7590 := ⟨rfl, rfl⟩

/-- Exodus 16:4 (Pym 82, 3937). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Mem, .Tet, .Yod, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Qof, .Tet, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Nun, .Samekh, .Nun, .Vav],
    [.He, .Yod, .Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 82 ∧ verseTotal .Hebrew v1_18 = 3937 := ⟨rfl, rfl⟩

/-- Exodus 16:5 (Pym 52, 3016). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Vav, .He, .Kaf, .Yod, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Shin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Qof, .Tet, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 52 ∧ verseTotal .Hebrew v1_19 = 3016 := ⟨rfl, rfl⟩

/-- Exodus 16:6 (Pym 58, 3690). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 58 ∧ verseTotal .Hebrew v1_20 = 3690 := ⟨rfl, rfl⟩

/-- Exodus 16:7 (Pym 59, 4172). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Het, .Nun, .Vav],
    [.Mem, .He],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Vav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 59 ∧ verseTotal .Hebrew v1_21 = 4172 := ⟨rfl, rfl⟩

/-- Exodus 16:8 (Pym 102, 7652). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Bet, .Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Shin, .Resh],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Het, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .Shin, .Bet, .Ayin],
    [.Bet, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Yod, .Nun, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Het, .Nun, .Vav],
    [.Mem, .He],
    [.Lamed, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Tav, .Lamed, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 102 ∧ verseTotal .Hebrew v1_22 = 7652 := ⟨rfl, rfl⟩

/-- Exodus 16:9 (Pym 58, 4583). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Resh, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Nun, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 58 ∧ verseTotal .Hebrew v1_23 = 4583 := ⟨rfl, rfl⟩

/-- Exodus 16:10 (Pym 59, 2657). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 59 ∧ verseTotal .Hebrew v1_24 = 2657 := ⟨rfl, rfl⟩

/-- Exodus 16:11 (Pym 18, 895). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 18 ∧ verseTotal .Hebrew v1_25 = 895 := ⟨rfl, rfl⟩

/-- Exodus 16:12 (Pym 82, 6530). -/
def v1_26 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Vav, .Nun, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Shin, .Resh],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.Tav, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 82 ∧ verseTotal .Hebrew v1_26 = 6530 := ⟨rfl, rfl⟩

/-- Exodus 16:13 (Pym 52, 3850). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Vav],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Alef, .Tav],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Bet, .Bet, .Qof, .Resh],
    [.He, .Yod, .Tav, .He],
    [.Shin, .Kaf, .Bet, .Tav],
    [.He, .Tet, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Het, .Nun, .He]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 52 ∧ verseTotal .Hebrew v1_27 = 3850 := ⟨rfl, rfl⟩

/-- Exodus 16:14 (Pym 44, 3001). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Shin, .Kaf, .Bet, .Tav],
    [.He, .Tet, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Dalet, .Qof],
    [.Mem, .Het, .Samekh, .Pe, .Samekh],
    [.Dalet, .Qof],
    [.Kaf, .Kaf, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 44 ∧ verseTotal .Hebrew v1_28 = 3001 := ⟨rfl, rfl⟩

/-- Exodus 16:15 (Pym 83, 3742). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Mem, .NunFinal],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed, .He]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 83 ∧ verseTotal .Hebrew v1_29 = 3742 := ⟨rfl, rfl⟩

/-- Exodus 16:16 (Pym 70, 5106). -/
def v1_30 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Tet, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Mem, .Resh],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Tav, .Qof, .Het, .Vav]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 70 ∧ verseTotal .Hebrew v1_30 = 5106 := ⟨rfl, rfl⟩

/-- Exodus 16:17 (Pym 33, 1658). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Qof, .Tet, .Vav],
    [.He, .Mem, .Resh, .Bet, .He],
    [.Vav, .He, .Mem, .Mem, .Ayin, .Yod, .Tet]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 33 ∧ verseTotal .Hebrew v1_31 = 1658 := ⟨rfl, rfl⟩

/-- Exodus 16:18 (Pym 50, 1963). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Dalet, .Vav],
    [.Bet, .Ayin, .Mem, .Resh],
    [.Vav, .Lamed, .Alef],
    [.He, .Ayin, .Dalet, .Yod, .PeFinal],
    [.He, .Mem, .Resh, .Bet, .He],
    [.Vav, .He, .Mem, .Mem, .Ayin, .Yod, .Tet],
    [.Lamed, .Alef],
    [.He, .Het, .Samekh, .Yod, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Qof, .Tet, .Vav]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 50 ∧ verseTotal .Hebrew v1_32 = 1963 := ⟨rfl, rfl⟩

/-- Exodus 16:19 (Pym 30, 2148). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 30 ∧ verseTotal .Hebrew v1_33 = 2148 := ⟨rfl, rfl⟩

/-- Exodus 16:20 (Pym 59, 4277). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Vav, .Tav, .Resh, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Shin],
    [.Vav, .Yod, .Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 59 ∧ verseTotal .Hebrew v1_34 = 4277 := ⟨rfl, rfl⟩

/-- Exodus 16:21 (Pym 38, 2509). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Qof, .Tet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Bet, .Bet, .Qof, .Resh],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Het, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Nun, .Mem, .Samekh]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 38 ∧ verseTotal .Hebrew v1_35 = 2509 := ⟨rfl, rfl⟩

/-- Exodus 16:22 (Pym 60, 2984). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Lamed, .Qof, .Tet, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Shin, .Nun, .Yod],
    [.He, .Ayin, .Mem, .Resh],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Mem, .Shin, .He]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 60 ∧ verseTotal .Hebrew v1_36 = 2984 := ⟨rfl, rfl⟩

/-- Exodus 16:23 (Pym 97, 8882). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Bet, .Tav, .Vav, .NunFinal],
    [.Shin, .Bet, .Tav],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Pe, .Vav],
    [.Alef, .Pe, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Shin, .Lamed, .Vav],
    [.Bet, .Shin, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .PeFinal],
    [.He, .Nun, .Yod, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 97 ∧ verseTotal .Hebrew v1_37 = 8882 := ⟨rfl, rfl⟩

/-- Exodus 16:24 (Pym 45, 2910). -/
def v1_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Yod, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.He, .Bet, .Qof, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Bet, .Alef, .Yod, .Shin],
    [.Vav, .Resh, .Mem, .He],
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Bet, .Vav]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 45 ∧ verseTotal .Hebrew v1_38 = 2910 := ⟨rfl, rfl⟩

/-- Exodus 16:25 (Pym 47, 2519). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Kaf, .Lamed, .He, .Vav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef, .He, .Vav],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 47 ∧ verseTotal .Hebrew v1_39 = 2519 := ⟨rfl, rfl⟩

/-- Exodus 16:26 (Pym 35, 2882). -/
def v1_40 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Lamed, .Qof, .Tet, .He, .Vav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 35 ∧ verseTotal .Hebrew v1_40 = 2882 := ⟨rfl, rfl⟩

/-- Exodus 16:27 (Pym 34, 1141). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Lamed, .Qof, .Tet],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 34 ∧ verseTotal .Hebrew v1_41 = 1141 := ⟨rfl, rfl⟩

/-- Exodus 16:28 (Pym 39, 3458). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Mem, .Alef, .Nun, .Tav, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .Yod]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 39 ∧ verseTotal .Hebrew v1_42 = 3458 := ⟨rfl, rfl⟩

/-- Exodus 16:29 (Pym 82, 5756). -/
def v1_43 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Shin, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Vav, .Mem, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Qof, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 82 ∧ verseTotal .Hebrew v1_43 = 5756 := ⟨rfl, rfl⟩

/-- Exodus 16:30 (Pym 18, 1284). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Ayin, .Yod]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 18 ∧ verseTotal .Hebrew v1_44 = 1284 := ⟨rfl, rfl⟩

/-- Exodus 16:31 (Pym 49, 3564). -/
def v1_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Mem, .NunFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Zayin, .Resh, .Ayin],
    [.Gimel, .Dalet],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Tet, .Ayin, .Mem, .Vav],
    [.Kaf, .Tsadi, .Pe, .Yod, .Het, .Tav],
    [.Bet, .Dalet, .Bet, .Shin]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 49 ∧ verseTotal .Hebrew v1_45 = 3564 := ⟨rfl, rfl⟩

/-- Exodus 16:32 (Pym 100, 7552). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef],
    [.He, .Ayin, .Mem, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 100 ∧ verseTotal .Hebrew v1_46 = 7552 := ⟨rfl, rfl⟩

/-- Exodus 16:33 (Pym 67, 5749). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het],
    [.Tsadi, .Nun, .Tsadi, .Nun, .Tav],
    [.Alef, .Het, .Tav],
    [.Vav, .Tav, .NunFinal],
    [.Shin, .Mem, .He],
    [.Mem, .Lamed, .Alef],
    [.He, .Ayin, .Mem, .Resh],
    [.Mem, .NunFinal],
    [.Vav, .He, .Nun, .Het],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 67 ∧ verseTotal .Hebrew v1_47 = 5749 := ⟨rfl, rfl⟩

/-- Exodus 16:34 (Pym 41, 3034). -/
def v1_48 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Nun, .Yod, .Het, .He, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Dalet, .Tav],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 41 ∧ verseTotal .Hebrew v1_48 = 3034 := ⟨rfl, rfl⟩

/-- Exodus 16:35 (Pym 68, 4414). -/
def v1_49 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Vav, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .NunFinal],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 68 ∧ verseTotal .Hebrew v1_49 = 4414 := ⟨rfl, rfl⟩

/-- Exodus 16:36 (Pym 18, 1414). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Mem, .Resh],
    [.Ayin, .Shin, .Resh, .Yod, .Tav],
    [.He, .Alef, .Yod, .Pe, .He],
    [.He, .Vav, .Alef]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 18 ∧ verseTotal .Hebrew v1_50 = 1414 := ⟨rfl, rfl⟩

/-- Exodus 17:1 (Pym 67, 3984). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .NunFinal],
    [.Lamed, .Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Resh, .Pe, .Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 67 ∧ verseTotal .Hebrew v1_51 = 3984 := ⟨rfl, rfl⟩

/-- Exodus 17:2 (Pym 68, 4996). -/
def v1_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Mem, .He],
    [.Tav, .Resh, .Yod, .Bet, .Vav, .NunFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Mem, .He],
    [.Tav, .Nun, .Samekh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 68 ∧ verseTotal .Hebrew v1_52 = 4996 := ⟨rfl, rfl⟩

/-- Exodus 17:3 (Pym 74, 4818). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Mem, .Alef],
    [.Shin, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.He, .Ayin, .Lamed, .Yod, .Tav, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Nun, .Yod],
    [.Bet, .Tsadi, .Mem, .Alef]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 74 ∧ verseTotal .Hebrew v1_53 = 4818 := ⟨rfl, rfl⟩

/-- Exodus 17:4 (Pym 42, 1982). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Samekh, .Qof, .Lamed, .Nun, .Yod]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 42 ∧ verseTotal .Hebrew v1_54 = 1982 := ⟨rfl, rfl⟩

/-- Exodus 17:5 (Pym 70, 4740). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Qof, .Het],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Mem, .Tet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Tav],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Alef, .Resh],
    [.Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 70 ∧ verseTotal .Hebrew v1_55 = 4740 := ⟨rfl, rfl⟩

/-- Exodus 17:6 (Pym 75, 4955). -/
def v1_56 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Tsadi, .Vav, .Resh],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .He, .Kaf, .Yod, .Tav],
    [.Bet, .Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .He],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 75 ∧ verseTotal .Hebrew v1_56 = 4955 := ⟨rfl, rfl⟩

/-- Exodus 17:7 (Pym 69, 4288). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Samekh, .He],
    [.Vav, .Mem, .Resh, .Yod, .Bet, .He],
    [.Ayin, .Lamed],
    [.Resh, .Yod, .Bet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Samekh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 69 ∧ verseTotal .Hebrew v1_57 = 4288 := ⟨rfl, rfl⟩

/-- Exodus 17:8 (Pym 26, 1340). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Pe, .Yod, .Dalet, .MemFinal]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 26 ∧ verseTotal .Hebrew v1_58 = 1340 := ⟨rfl, rfl⟩

/-- Exodus 17:9 (Pym 72, 3477). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Het, .Resh],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Alef],
    [.He, .Lamed, .Het, .MemFinal],
    [.Bet, .Ayin, .Mem, .Lamed, .Qof],
    [.Mem, .Het, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .Gimel, .Bet, .Ayin, .He],
    [.Vav, .Mem, .Tet, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Yod]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 72 ∧ verseTotal .Hebrew v1_59 = 3477 := ⟨rfl, rfl⟩

/-- Exodus 17:10 (Pym 54, 3794). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Shin, .He],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Bet, .Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Mem, .Shin, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Het, .Vav, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Resh, .Alef, .Shin],
    [.He, .Gimel, .Bet, .Ayin, .He]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 54 ∧ verseTotal .Hebrew v1_60 = 3794 := ⟨rfl, rfl⟩

/-- Exodus 17:11 (Pym 47, 3000). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .MemFinal],
    [.Mem, .Shin, .He],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Gimel, .Bet, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Nun, .Yod, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Gimel, .Bet, .Resh],
    [.Ayin, .Mem, .Lamed, .Qof]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 47 ∧ verseTotal .Hebrew v1_61 = 3000 := ⟨rfl, rfl⟩

/-- Exodus 17:12 (Pym 91, 4264). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Yod],
    [.Mem, .Shin, .He],
    [.Kaf, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Het, .Vav, .Resh],
    [.Tav, .Mem, .Kaf, .Vav],
    [.Bet, .Yod, .Dalet, .Yod, .Vav],
    [.Mem, .Zayin, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Mem, .Zayin, .He],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Alef, .Mem, .Vav, .Nun, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 91 ∧ verseTotal .Hebrew v1_62 = 4264 := ⟨rfl, rfl⟩

/-- Exodus 17:13 (Pym 28, 2239). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .Shin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 28 ∧ verseTotal .Hebrew v1_63 = 2239 := ⟨rfl, rfl⟩

/-- Exodus 17:14 (Pym 70, 5179). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .Tav, .Bet],
    [.Zayin, .Alef, .Tav],
    [.Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Het, .He],
    [.Alef, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 70 ∧ verseTotal .Hebrew v1_64 = 5179 := ⟨rfl, rfl⟩

/-- Exodus 17:15 (Pym 26, 1279). -/
def v1_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Shin, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Samekh, .Yod]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 26 ∧ verseTotal .Hebrew v1_65 = 1279 := ⟨rfl, rfl⟩

/-- Exodus 17:16 (Pym 35, 1365). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh],
    [.Yod, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Mem, .Lamed, .Qof],
    [.Mem, .Dalet, .Resh],
    [.Dalet, .Resh]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 35 ∧ verseTotal .Hebrew v1_66 = 1365 := ⟨rfl, rfl⟩

/-- Exodus 18:1 (Pym 75, 6035). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .Tav, .Resh, .Vav],
    [.Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 75 ∧ verseTotal .Hebrew v1_67 = 6035 := ⟨rfl, rfl⟩

/-- Exodus 18:2 (Pym 35, 3933). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Tav, .Resh, .Vav],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Resh, .He],
    [.Alef, .Shin, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Het, .Resh],
    [.Shin, .Lamed, .Vav, .Het, .Yod, .He]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 35 ∧ verseTotal .Hebrew v1_68 = 3933 := ⟨rfl, rfl⟩

/-- Exodus 18:3 (Pym 44, 3723). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Gimel, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 44 ∧ verseTotal .Hebrew v1_69 = 3723 := ⟨rfl, rfl⟩

/-- Exodus 18:4 (Pym 41, 1861). -/
def v1_70 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Alef, .Lamed, .Yod, .Ayin, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.Bet, .Ayin, .Zayin, .Resh, .Yod],
    [.Vav, .Yod, .Tsadi, .Lamed, .Nun, .Yod],
    [.Mem, .Het, .Resh, .Bet],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 41 ∧ verseTotal .Hebrew v1_70 = 1861 := ⟨rfl, rfl⟩

/-- Exodus 18:5 (Pym 55, 4095). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Tav, .Resh, .Vav],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Shin, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Het, .Nun, .He],
    [.Shin, .MemFinal],
    [.He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 55 ∧ verseTotal .Hebrew v1_71 = 4095 := ⟨rfl, rfl⟩

/-- Exodus 18:6 (Pym 43, 3127). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Nun, .Yod],
    [.Het, .Tav, .Nun, .KafFinal],
    [.Yod, .Tav, .Resh, .Vav],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .He],
    [.Ayin, .Mem, .He]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 43 ∧ verseTotal .Hebrew v1_72 = 3127 := ⟨rfl, rfl⟩

/-- Exodus 18:7 (Pym 57, 4281). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Het, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Qof],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Alef, .He, .Lamed, .He]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 57 ∧ verseTotal .Hebrew v1_73 = 4281 := ⟨rfl, rfl⟩

/-- Exodus 18:8 (Pym 80, 6793). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Het, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tav, .Lamed, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 80 ∧ verseTotal .Hebrew v1_74 = 6793 := ⟨rfl, rfl⟩

/-- Exodus 18:9 (Pym 49, 3370). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Dalet],
    [.Yod, .Tav, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 49 ∧ verseTotal .Hebrew v1_75 = 3370 := ⟨rfl, rfl⟩

/-- Exodus 18:10 (Pym 67, 5467). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Tav, .Resh, .Vav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 67 ∧ verseTotal .Hebrew v1_76 = 5467 := ⟨rfl, rfl⟩

/-- Exodus 18:11 (Pym 44, 2160). -/
def v1_77 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Zayin, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 44 ∧ verseTotal .Hebrew v1_77 = 2160 := ⟨rfl, rfl⟩

/-- Exodus 18:12 (Pym 74, 4209). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Tav, .Resh, .Vav],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Vav, .Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 74 ∧ verseTotal .Hebrew v1_78 = 4209 := ⟨rfl, rfl⟩

/-- Exodus 18:13 (Pym 50, 3755). -/
def v1_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Shin, .He],
    [.Lamed, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 50 ∧ verseTotal .Hebrew v1_79 = 3755 := ⟨rfl, rfl⟩

/-- Exodus 18:14 (Pym 90, 6532). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Lamed, .Bet, .Dalet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Ayin, .Dalet],
    [.Ayin, .Resh, .Bet]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 90 ∧ verseTotal .Hebrew v1_80 = 6532 := ⟨rfl, rfl⟩

/-- Exodus 18:15 (Pym 33, 1915). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Het, .Tav, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 33 ∧ verseTotal .Hebrew v1_81 = 1915 := ⟨rfl, rfl⟩

/-- Exodus 18:16 (Pym 64, 4452). -/
def v1_82 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Pe, .Tet, .Tav, .Yod],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Qof, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Vav, .Resh, .Tav, .Yod, .Vav]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 64 ∧ verseTotal .Hebrew v1_82 = 4452 := ⟨rfl, rfl⟩

/-- Exodus 18:17 (Pym 33, 2648). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Tet, .Vav, .Bet],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 33 ∧ verseTotal .Hebrew v1_83 = 2648 := ⟨rfl, rfl⟩

/-- Exodus 18:18 (Pym 51, 3060). -/
def v1_84 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Lamed],
    [.Tav, .Bet, .Lamed],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Gimel, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Mem, .KafFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Ayin, .Shin, .He, .Vav],
    [.Lamed, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 51 ∧ verseTotal .Hebrew v1_84 = 3060 := ⟨rfl, rfl⟩

/-- Exodus 18:19 (Pym 69, 3802). -/
def v1_85 : VerseOf .Hebrew := [
    [.Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Alef, .Yod, .Ayin, .Tsadi, .KafFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Yod, .He],
    [.Alef, .Tav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Mem, .Vav, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 69 ∧ verseTotal .Hebrew v1_85 = 3802 := ⟨rfl, rfl⟩

/-- Exodus 18:20 (Pym 63, 6089). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .He, .Zayin, .He, .Resh, .Tav, .He],
    [.Alef, .Tav, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Vav, .Resh, .Tav],
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .Vav, .NunFinal]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 63 ∧ verseTotal .Hebrew v1_86 = 6089 := ⟨rfl, rfl⟩

/-- Exodus 18:21 (Pym 83, 7991). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Het, .Zayin, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Yod, .Resh, .Alef, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Alef, .Mem, .Tav],
    [.Shin, .Nun, .Alef, .Yod],
    [.Bet, .Tsadi, .Ayin],
    [.Vav, .Shin, .Mem, .Tav],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Ayin, .Shin, .Resh, .Tav]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 83 ∧ verseTotal .Hebrew v1_87 = 7991 := ⟨rfl, rfl⟩

/-- Exodus 18:22 (Pym 73, 3834). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Qof, .Tet, .NunFinal],
    [.Yod, .Shin, .Pe, .Tet, .Vav],
    [.He, .MemFinal],
    [.Vav, .He, .Qof, .Lamed],
    [.Mem, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Nun, .Shin, .Alef, .Vav],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 73 ∧ verseTotal .Hebrew v1_88 = 3834 := ⟨rfl, rfl⟩

/-- Exodus 18:23 (Pym 57, 3141). -/
def v1_89 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Vav, .Tsadi, .Vav, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Lamed, .Tav],
    [.Ayin, .Mem, .Dalet],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Lamed],
    [.Mem, .Qof, .Mem, .Vav],
    [.Yod, .Bet, .Alef],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 57 ∧ verseTotal .Hebrew v1_89 = 3141 := ⟨rfl, rfl⟩

/-- Exodus 18:24 (Pym 28, 2579). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Shin, .He],
    [.Lamed, .Qof, .Vav, .Lamed],
    [.Het, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 28 ∧ verseTotal .Hebrew v1_90 = 2579 := ⟨rfl, rfl⟩

/-- Exodus 18:25 (Pym 71, 7306). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Resh, .Yod],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod],
    [.Ayin, .Shin, .Resh, .Tav]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 71 ∧ verseTotal .Hebrew v1_91 = 7306 := ⟨rfl, rfl⟩

/-- Exodus 18:26 (Pym 55, 3803). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Qof, .Shin, .He],
    [.Yod, .Bet, .Yod, .Alef, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Qof, .Tet, .NunFinal],
    [.Yod, .Shin, .Pe, .Vav, .Tet, .Vav],
    [.He, .MemFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 55 ∧ verseTotal .Hebrew v1_92 = 3803 := ⟨rfl, rfl⟩

/-- Exodus 18:27 (Pym 26, 1994). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Het, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 26 ∧ verseTotal .Hebrew v1_93 = 1994 := ⟨rfl, rfl⟩

/-- Exodus 19:1 (Pym 49, 3264). -/
def v1_94 : VerseOf .Hebrew := [
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 49 ∧ verseTotal .Hebrew v1_94 = 3264 := ⟨rfl, rfl⟩

/-- Exodus 19:2 (Pym 52, 2487). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Resh, .Pe, .Yod, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Gimel, .Dalet],
    [.He, .He, .Resh]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 52 ∧ verseTotal .Hebrew v1_95 = 2487 := ⟨rfl, rfl⟩

/-- Exodus 19:3 (Pym 65, 3885). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Tav, .Gimel, .Yod, .Dalet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 65 ∧ verseTotal .Hebrew v1_96 = 3885 := ⟨rfl, rfl⟩

/-- Exodus 19:4 (Pym 52, 4934). -/
def v1_97 : VerseOf .Hebrew := [
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Nun, .Pe, .Yod],
    [.Nun, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Bet, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 52 ∧ verseTotal .Hebrew v1_97 = 4934 := ⟨rfl, rfl⟩

/-- Exodus 19:5 (Pym 62, 5185). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Mem, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 62 ∧ verseTotal .Hebrew v1_98 = 5185 := ⟨rfl, rfl⟩

/-- Exodus 19:6 (Pym 54, 4036). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Gimel, .Vav, .Yod],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Lamed, .He],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 54 ∧ verseTotal .Hebrew v1_99 = 4036 := ⟨rfl, rfl⟩

/-- Exodus 19:7 (Pym 55, 2951). -/
def v1_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 55 ∧ verseTotal .Hebrew v1_100 = 2951 := ⟨rfl, rfl⟩

/-- Exodus 19:8 (Pym 58, 3258). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 58 ∧ verseTotal .Hebrew v1_101 = 3258 := ⟨rfl, rfl⟩

/-- Exodus 19:9 (Pym 92, 3797). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Ayin, .Bet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Yod, .Shin, .Mem, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .KafFinal],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 92 ∧ verseTotal .Hebrew v1_102 = 3797 := ⟨rfl, rfl⟩

/-- Exodus 19:10 (Pym 45, 2924). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Mem, .Het, .Resh],
    [.Vav, .Kaf, .Bet, .Samekh, .Vav],
    [.Shin, .Mem, .Lamed, .Tav, .MemFinal]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 45 ∧ verseTotal .Hebrew v1_103 = 2924 := ⟨rfl, rfl⟩

/-- Exodus 19:11 (Pym 56, 2691). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Nun, .Kaf, .Nun, .Yod, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 56 ∧ verseTotal .Hebrew v1_104 = 2691 := ⟨rfl, rfl⟩

/-- Exodus 19:12 (Pym 59, 4280). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Bet, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .He, .Resh],
    [.Vav, .Nun, .Gimel, .Ayin],
    [.Bet, .Qof, .Tsadi, .He, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .He, .Resh],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 59 ∧ verseTotal .Hebrew v1_105 = 4280 := ⟨rfl, rfl⟩

/-- Exodus 19:13 (Pym 63, 2690). -/
def v1_106 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Ayin],
    [.Bet, .Vav],
    [.Yod, .Dalet],
    [.Kaf, .Yod],
    [.Samekh, .Qof, .Vav, .Lamed],
    [.Yod, .Samekh, .Qof, .Lamed],
    [.Alef, .Vav],
    [.Yod, .Resh, .He],
    [.Yod, .Yod, .Resh, .He],
    [.Alef, .MemFinal],
    [.Bet, .He, .Mem, .He],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Het, .Yod, .He],
    [.Bet, .Mem, .Shin, .KafFinal],
    [.He, .Yod, .Bet, .Lamed],
    [.He, .Mem, .He],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .He, .Resh]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 63 ∧ verseTotal .Hebrew v1_106 = 2690 := ⟨rfl, rfl⟩

/-- Exodus 19:14 (Pym 38, 2861). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Shin, .He],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Kaf, .Bet, .Samekh, .Vav],
    [.Shin, .Mem, .Lamed, .Tav, .MemFinal]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 38 ∧ verseTotal .Hebrew v1_107 = 2861 := ⟨rfl, rfl⟩

/-- Exodus 19:15 (Pym 38, 2831). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Vav],
    [.Nun, .Kaf, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .He]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 38 ∧ verseTotal .Hebrew v1_108 = 2831 := ⟨rfl, rfl⟩

/-- Exodus 19:16 (Pym 77, 4774). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Bet, .He, .Yod, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Lamed, .Tav],
    [.Vav, .Bet, .Resh, .Qof, .Yod, .MemFinal],
    [.Vav, .Ayin, .Nun, .NunFinal],
    [.Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.He, .He, .Resh],
    [.Vav, .Qof, .Lamed],
    [.Shin, .Pe, .Resh],
    [.Het, .Zayin, .Qof],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 77 ∧ verseTotal .Hebrew v1_109 = 4774 := ⟨rfl, rfl⟩

/-- Exodus 19:17 (Pym 47, 3948). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Bet, .Tav, .Het, .Tav, .Yod, .Tav],
    [.He, .He, .Resh]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 47 ∧ verseTotal .Hebrew v1_110 = 3948 := ⟨rfl, rfl⟩

/-- Exodus 19:18 (Pym 64, 4049). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Ayin, .Shin, .NunFinal],
    [.Kaf, .Lamed, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Shin, .Nun, .Vav],
    [.Kaf, .Ayin, .Shin, .NunFinal],
    [.He, .Kaf, .Bet, .Shin, .NunFinal],
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.Kaf, .Lamed],
    [.He, .He, .Resh],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 64 ∧ verseTotal .Hebrew v1_111 = 4049 := ⟨rfl, rfl⟩

/-- Exodus 19:19 (Pym 46, 1967). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Het, .Zayin, .Qof],
    [.Mem, .Alef, .Dalet],
    [.Mem, .Shin, .He],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Ayin, .Nun, .Nun, .Vav],
    [.Bet, .Qof, .Vav, .Lamed]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 46 ∧ verseTotal .Hebrew v1_112 = 1967 := ⟨rfl, rfl⟩

/-- Exodus 19:20 (Pym 52, 3344). -/
def v1_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .He]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 52 ∧ verseTotal .Hebrew v1_113 = 3344 := ⟨rfl, rfl⟩

/-- Exodus 19:21 (Pym 50, 2663). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Resh, .Dalet],
    [.He, .Ayin, .Dalet],
    [.Bet, .Ayin, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .He, .Resh, .Samekh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Resh, .Bet]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 50 ∧ verseTotal .Hebrew v1_114 = 2663 := ⟨rfl, rfl⟩

/-- Exodus 19:22 (Pym 40, 2047). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Nun, .Gimel, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .He, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 40 ∧ verseTotal .Hebrew v1_115 = 2047 := ⟨rfl, rfl⟩

/-- Exodus 19:23 (Pym 67, 4483). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .Tav],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.He, .Ayin, .Dalet, .Tav, .He],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Bet, .Lamed],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.Vav, .Qof, .Dalet, .Shin, .Tav, .Vav]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 67 ∧ verseTotal .Hebrew v1_116 = 4483 := ⟨rfl, rfl⟩

/-- Exodus 19:24 (Pym 69, 3606). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Resh, .Dalet],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Resh, .Samekh, .Vav],
    [.Lamed, .Ayin, .Lamed, .Tav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Resh, .TsadiFinal],
    [.Bet, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 69 ∧ verseTotal .Hebrew v1_117 = 3606 := ⟨rfl, rfl⟩

/-- Exodus 19:25 (Pym 21, 1044). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 21 ∧ verseTotal .Hebrew v1_118 = 1044 := ⟨rfl, rfl⟩

/-- Exodus 20:1 (Pym 28, 1332). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 28 ∧ verseTotal .Hebrew v1_119 = 1332 := ⟨rfl, rfl⟩

/-- Exodus 20:2 (Pym 41, 2495). -/
def v1_120 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 41 ∧ verseTotal .Hebrew v1_120 = 2495 := ⟨rfl, rfl⟩

/-- Exodus 20:3 (Pym 23, 696). -/
def v1_121 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 23 ∧ verseTotal .Hebrew v1_121 = 696 := ⟨rfl, rfl⟩

/-- Exodus 20:4 (Pym 59, 6072). -/
def v1_122 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Tav, .Mem, .Vav, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 59 ∧ verseTotal .Hebrew v1_122 = 6072 := ⟨rfl, rfl⟩

/-- Exodus 20:5 (Pym 74, 4677). -/
def v1_123 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Qof, .Nun, .Alef],
    [.Pe, .Qof, .Dalet],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Nun, .Alef, .Yod]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 74 ∧ verseTotal .Hebrew v1_123 = 4677 := ⟨rfl, rfl⟩

/-- Exodus 20:6 (Pym 29, 1824). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .Yod],
    [.Vav, .Lamed, .Shin, .Mem, .Resh, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 29 ∧ verseTotal .Hebrew v1_124 = 1824 := ⟨rfl, rfl⟩

/-- Exodus 20:7 (Pym 51, 4451). -/
def v1_125 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Qof, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Lamed, .Shin, .Vav, .Alef]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 51 ∧ verseTotal .Hebrew v1_125 = 4451 := ⟨rfl, rfl⟩

/-- Exodus 20:8 (Pym 18, 1837). -/
def v1_126 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 18 ∧ verseTotal .Hebrew v1_126 = 1837 := ⟨rfl, rfl⟩

/-- Exodus 20:9 (Pym 24, 2923). -/
def v1_127 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav, .KafFinal]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 24 ∧ verseTotal .Hebrew v1_127 = 2923 := ⟨rfl, rfl⟩

/-- Exodus 20:10 (Pym 75, 5515). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Shin, .Bet, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .Tav, .KafFinal],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Gimel, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 75 ∧ verseTotal .Hebrew v1_128 = 5515 := ⟨rfl, rfl⟩

/-- Exodus 20:11 (Pym 86, 7028). -/
def v1_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Nun, .Het],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Bet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Tav],
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .He, .Vav]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 86 ∧ verseTotal .Hebrew v1_129 = 7028 := ⟨rfl, rfl⟩

/-- Exodus 20:12 (Pym 53, 2783). -/
def v1_130 : VerseOf .Hebrew := [
    [.Kaf, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Resh, .Kaf, .Vav, .NunFinal],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 53 ∧ verseTotal .Hebrew v1_130 = 2783 := ⟨rfl, rfl⟩

/-- Exodus 20:13 (Pym 6, 729). -/
def v1_131 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Resh, .Tsadi, .Het]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 6 ∧ verseTotal .Hebrew v1_131 = 729 := ⟨rfl, rfl⟩

/-- Exodus 20:14 (Pym 6, 562). -/
def v1_132 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Nun, .Alef, .PeFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 6 ∧ verseTotal .Hebrew v1_132 = 562 := ⟨rfl, rfl⟩

/-- Exodus 20:15 (Pym 6, 486). -/
def v1_133 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Nun, .Bet]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 6 ∧ verseTotal .Hebrew v1_133 = 486 := ⟨rfl, rfl⟩

/-- Exodus 20:16 (Pym 15, 1522). -/
def v1_134 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Bet, .Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 15 ∧ verseTotal .Hebrew v1_134 = 1522 := ⟨rfl, rfl⟩

/-- Exodus 20:17 (Pym 54, 4855). -/
def v1_135 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Het, .Mem, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Het, .Mem, .Dalet],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Vav],
    [.Vav, .Shin, .Vav, .Resh, .Vav],
    [.Vav, .Het, .Mem, .Resh, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Resh, .Ayin, .KafFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 54 ∧ verseTotal .Hebrew v1_135 = 4855 := ⟨rfl, rfl⟩

/-- Exodus 20:18 (Pym 67, 5063). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Resh, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Vav, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Pe, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .He, .Resh],
    [.Ayin, .Shin, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Nun, .Ayin, .Vav],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Mem, .Resh, .Het, .Qof]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 67 ∧ verseTotal .Hebrew v1_136 = 5063 := ⟨rfl, rfl⟩

/-- Exodus 20:19 (Pym 49, 3019). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Mem, .Ayin, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Nun, .Mem, .Vav, .Tav]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 49 ∧ verseTotal .Hebrew v1_137 = 3019 := ⟨rfl, rfl⟩

/-- Exodus 20:20 (Pym 76, 5326). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Nun, .Samekh, .Vav, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Alef],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Yod, .Resh, .Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Tav, .Het, .Tet, .Alef, .Vav]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 76 ∧ verseTotal .Hebrew v1_138 = 5326 := ⟨rfl, rfl⟩

/-- Exodus 20:21 (Pym 37, 2645). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Resh, .Het, .Qof],
    [.Vav, .Mem, .Shin, .He],
    [.Nun, .Gimel, .Shin],
    [.Alef, .Lamed],
    [.He, .Ayin, .Resh, .Pe, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 37 ∧ verseTotal .Hebrew v1_139 = 2645 := ⟨rfl, rfl⟩

/-- Exodus 20:22 (Pym 56, 4352). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 56 ∧ verseTotal .Hebrew v1_140 = 4352 := ⟨rfl, rfl⟩

/-- Exodus 20:23 (Pym 34, 2437). -/
def v1_141 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Zayin, .He, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 34 ∧ verseTotal .Hebrew v1_141 = 2437 := ⟨rfl, rfl⟩

/-- Exodus 20:24 (Pym 87, 6952). -/
def v1_142 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Dalet, .Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Vav, .Zayin, .Bet, .Het, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Lamed, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Qof, .Resh, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Zayin, .Kaf, .Yod, .Resh],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Alef, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .Yod, .KafFinal]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 87 ∧ verseTotal .Hebrew v1_142 = 6952 := ⟨rfl, rfl⟩

/-- Exodus 20:25 (Pym 52, 3775). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .He],
    [.Alef, .Tav, .He, .NunFinal],
    [.Gimel, .Zayin, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Het, .Resh, .Bet, .KafFinal],
    [.He, .Nun, .Pe, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Het, .Lamed, .Lamed, .He]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 52 ∧ verseTotal .Hebrew v1_143 = 3775 := ⟨rfl, rfl⟩

/-- Exodus 20:26 (Pym 37, 3033). -/
def v1_144 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Lamed, .He],
    [.Bet, .Mem, .Ayin, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Lamed, .He],
    [.Ayin, .Resh, .Vav, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 37 ∧ verseTotal .Hebrew v1_144 = 3033 := ⟨rfl, rfl⟩

/-- Exodus 21:1 (Pym 24, 1992). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 24 ∧ verseTotal .Hebrew v1_145 = 1992 := ⟨rfl, rfl⟩

/-- Exodus 21:2 (Pym 40, 3436). -/
def v1_146 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Qof, .Nun, .He],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Vav, .Bet, .Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Het, .Pe, .Shin, .Yod],
    [.Het, .Nun, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 40 ∧ verseTotal .Hebrew v1_146 = 3436 := ⟨rfl, rfl⟩

/-- Exodus 21:3 (Pym 39, 1733). -/
def v1_147 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Gimel, .Pe, .Vav],
    [.Yod, .Bet, .Alef],
    [.Bet, .Gimel, .Pe, .Vav],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 39 ∧ verseTotal .Hebrew v1_147 = 1733 := ⟨rfl, rfl⟩

/-- Exodus 21:4 (Pym 63, 2678). -/
def v1_148 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Shin, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Yod, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Bet, .Gimel, .Pe, .Vav]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 63 ∧ verseTotal .Hebrew v1_148 = 2678 := ⟨rfl, rfl⟩

/-- Exodus 21:5 (Pym 46, 3606). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Alef],
    [.Het, .Pe, .Shin, .Yod]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 46 ∧ verseTotal .Hebrew v1_149 = 3606 := ⟨rfl, rfl⟩

/-- Exodus 21:6 (Pym 70, 2993). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Yod, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Dalet, .Lamed, .Tav],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Vav, .Zayin, .He],
    [.Vav, .Resh, .Tsadi, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Vav],
    [.Bet, .Mem, .Resh, .Tsadi, .Ayin],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Ayin, .Lamed, .MemFinal]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 70 ∧ verseTotal .Hebrew v1_150 = 2993 := ⟨rfl, rfl⟩

/-- Exodus 21:7 (Pym 34, 2666). -/
def v1_151 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Kaf, .Tsadi, .Alef, .Tav],
    [.He, .Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 34 ∧ verseTotal .Hebrew v1_151 = 2666 := ⟨rfl, rfl⟩

/-- Exodus 21:8 (Pym 54, 2399). -/
def v1_152 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Dalet, .He],
    [.Vav, .He, .Pe, .Dalet, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Shin, .Lamed],
    [.Lamed, .Mem, .Kaf, .Resh, .He],
    [.Bet, .Bet, .Gimel, .Dalet, .Vav],
    [.Bet, .He]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 54 ∧ verseTotal .Hebrew v1_152 = 2399 := ⟨rfl, rfl⟩

/-- Exodus 21:9 (Pym 29, 1616). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Bet, .Nun, .Vav],
    [.Yod, .Yod, .Ayin, .Dalet, .Nun, .He],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.He, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .He]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 29 ∧ verseTotal .Hebrew v1_153 = 1616 := ⟨rfl, rfl⟩

/-- Exodus 21:10 (Pym 31, 2646). -/
def v1_154 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Het, .Resh, .Tav],
    [.Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Shin, .Alef, .Resh, .He],
    [.Kaf, .Samekh, .Vav, .Tav, .He],
    [.Vav, .Ayin, .Nun, .Tav, .He],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Resh, .Ayin]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 31 ∧ verseTotal .Hebrew v1_154 = 2646 := ⟨rfl, rfl⟩

/-- Exodus 21:11 (Pym 31, 1595). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Lamed, .Shin],
    [.Alef, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .He],
    [.Vav, .Yod, .Tsadi, .Alef, .He],
    [.Het, .Nun, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 31 ∧ verseTotal .Hebrew v1_155 = 1595 := ⟨rfl, rfl⟩

/-- Exodus 21:12 (Pym 16, 1724). -/
def v1_156 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Mem, .Tav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 16 ∧ verseTotal .Hebrew v1_156 = 1724 := ⟨rfl, rfl⟩

/-- Exodus 21:13 (Pym 44, 2804). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Dalet, .He],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Nun, .He],
    [.Lamed, .Yod, .Dalet, .Vav],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 44 ∧ verseTotal .Hebrew v1_157 = 2804 := ⟨rfl, rfl⟩

/-- Exodus 21:14 (Pym 42, 2567). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Zayin, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Lamed, .He, .Resh, .Gimel, .Vav],
    [.Bet, .Ayin, .Resh, .Mem, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het, .Yod],
    [.Tav, .Qof, .Het, .Nun, .Vav],
    [.Lamed, .Mem, .Vav, .Tav]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 42 ∧ verseTotal .Hebrew v1_158 = 2567 := ⟨rfl, rfl⟩

/-- Exodus 21:15 (Pym 19, 1045). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Kaf, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 19 ∧ verseTotal .Hebrew v1_159 = 1045 := ⟨rfl, rfl⟩

/-- Exodus 21:16 (Pym 28, 1755). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Nun, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Mem, .Kaf, .Resh, .Vav],
    [.Vav, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 28 ∧ verseTotal .Hebrew v1_160 = 1755 := ⟨rfl, rfl⟩

/-- Exodus 21:17 (Pym 20, 1180). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Qof, .Lamed, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 20 ∧ verseTotal .Hebrew v1_161 = 1180 := ⟨rfl, rfl⟩

/-- Exodus 21:18 (Pym 53, 3137). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Yod, .Bet, .NunFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Alef, .Bet, .NunFinal],
    [.Alef, .Vav],
    [.Bet, .Alef, .Gimel, .Resh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Lamed, .Mem, .Shin, .Kaf, .Bet]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 53 ∧ verseTotal .Hebrew v1_162 = 3137 := ⟨rfl, rfl⟩

/-- Exodus 21:19 (Pym 49, 4012). -/
def v1_163 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Mem, .Shin, .Ayin, .Nun, .Tav, .Vav],
    [.Vav, .Nun, .Qof, .He],
    [.He, .Mem, .Kaf, .He],
    [.Resh, .Qof],
    [.Shin, .Bet, .Tav, .Vav],
    [.Yod, .Tav, .NunFinal],
    [.Vav, .Resh, .Pe, .Alef],
    [.Yod, .Resh, .Pe, .Alef]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 49 ∧ verseTotal .Hebrew v1_163 = 4012 := ⟨rfl, rfl⟩

/-- Exodus 21:20 (Pym 43, 3697). -/
def v1_164 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .Vav],
    [.Bet, .Shin, .Bet, .Tet],
    [.Vav, .Mem, .Tav],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Nun, .Qof, .MemFinal],
    [.Yod, .Nun, .Qof, .MemFinal]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 43 ∧ verseTotal .Hebrew v1_164 = 3697 := ⟨rfl, rfl⟩

/-- Exodus 21:21 (Pym 32, 744). -/
def v1_165 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Vav],
    [.Yod, .Vav, .Mem, .Yod, .MemFinal],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .Qof, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 32 ∧ verseTotal .Hebrew v1_165 = 744 := ⟨rfl, rfl⟩

/-- Exodus 21:22 (Pym 81, 4934). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Nun, .Tsadi, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Pe, .Vav],
    [.Alef, .Shin, .He],
    [.He, .Resh, .He],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Yod, .Lamed, .Dalet, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Samekh, .Vav, .NunFinal],
    [.Ayin, .Nun, .Vav, .Shin],
    [.Yod, .Ayin, .Nun, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Bet, .Ayin, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Pe, .Lamed, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 81 ∧ verseTotal .Hebrew v1_166 = 4934 := ⟨rfl, rfl⟩

/-- Exodus 21:23 (Pym 25, 2723). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Samekh, .Vav, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Nun, .Pe, .Shin],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 25 ∧ verseTotal .Hebrew v1_167 = 2723 := ⟨rfl, rfl⟩

/-- Exodus 21:24 (Pym 32, 4686). -/
def v1_168 : VerseOf .Hebrew := [
    [.Ayin, .Yod, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Shin, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Shin, .NunFinal],
    [.Yod, .Dalet],
    [.Tav, .Het, .Tav],
    [.Yod, .Dalet],
    [.Resh, .Gimel, .Lamed],
    [.Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 32 ∧ verseTotal .Hebrew v1_168 = 4686 := ⟨rfl, rfl⟩

/-- Exodus 21:25 (Pym 33, 3428). -/
def v1_169 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Yod, .He],
    [.Tav, .Het, .Tav],
    [.Kaf, .Vav, .Yod, .He],
    [.Pe, .Tsadi, .Ayin],
    [.Tav, .Het, .Tav],
    [.Pe, .Tsadi, .Ayin],
    [.Het, .Bet, .Vav, .Resh, .He],
    [.Tav, .Het, .Tav],
    [.Het, .Bet, .Vav, .Resh, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 33 ∧ verseTotal .Hebrew v1_169 = 3428 := ⟨rfl, rfl⟩

/-- Exodus 21:26 (Pym 52, 4475). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Alef, .Mem, .Tav, .Vav],
    [.Vav, .Shin, .Het, .Tav, .He],
    [.Lamed, .Het, .Pe, .Shin, .Yod],
    [.Yod, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Tav, .Het, .Tav],
    [.Ayin, .Yod, .Nun, .Vav]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 52 ∧ verseTotal .Hebrew v1_170 = 4475 := ⟨rfl, rfl⟩

/-- Exodus 21:27 (Pym 38, 3409). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Shin, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Vav],
    [.Shin, .NunFinal],
    [.Alef, .Mem, .Tav, .Vav],
    [.Yod, .Pe, .Yod, .Lamed],
    [.Lamed, .Het, .Pe, .Shin, .Yod],
    [.Yod, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Vav]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 38 ∧ verseTotal .Hebrew v1_171 = 3409 := ⟨rfl, rfl⟩

/-- Exodus 21:28 (Pym 60, 5128). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .Het],
    [.Shin, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Vav, .Mem, .Tav],
    [.Samekh, .Qof, .Vav, .Lamed],
    [.Yod, .Samekh, .Qof, .Lamed],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh, .Vav],
    [.Vav, .Bet, .Ayin, .Lamed],
    [.He, .Shin, .Vav, .Resh],
    [.Nun, .Qof, .Yod]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 60 ∧ verseTotal .Hebrew v1_172 = 5128 := ⟨rfl, rfl⟩

/-- Exodus 21:29 (Pym 73, 5079). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Vav, .Resh],
    [.Nun, .Gimel, .Het],
    [.He, .Vav, .Alef],
    [.Mem, .Tav, .Mem, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Vav, .He, .Vav, .Ayin, .Dalet],
    [.Bet, .Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Resh, .Nun, .Vav],
    [.Vav, .He, .Mem, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.He, .Shin, .Vav, .Resh],
    [.Yod, .Samekh, .Qof, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 73 ∧ verseTotal .Hebrew v1_173 = 5079 := ⟨rfl, rfl⟩

/-- Exodus 21:30 (Pym 39, 3662). -/
def v1_174 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Pe, .Resh],
    [.Yod, .Vav, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Pe, .Dalet, .Yod, .NunFinal],
    [.Nun, .Pe, .Shin, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Shin, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 39 ∧ verseTotal .Hebrew v1_174 = 3662 := ⟨rfl, rfl⟩

/-- Exodus 21:31 (Pym 28, 1397). -/
def v1_175 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Gimel, .Het],
    [.Alef, .Vav],
    [.Bet, .Tav],
    [.Yod, .Gimel, .Het],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.He, .Zayin, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 28 ∧ verseTotal .Hebrew v1_175 = 1397 := ⟨rfl, rfl⟩

/-- Exodus 21:32 (Pym 48, 3300). -/
def v1_176 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .Gimel, .Het],
    [.He, .Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Alef, .Mem, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .He, .Shin, .Vav, .Resh],
    [.Yod, .Samekh, .Qof, .Lamed]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 48 ∧ verseTotal .Hebrew v1_176 = 3300 := ⟨rfl, rfl⟩

/-- Exodus 21:33 (Pym 50, 3299). -/
def v1_177 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Pe, .Tav, .Het],
    [.Alef, .Yod, .Shin],
    [.Bet, .Vav, .Resh],
    [.Alef, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Kaf, .Resh, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Samekh, .Nun, .Vav],
    [.Vav, .Nun, .Pe, .Lamed],
    [.Shin, .Mem, .He],
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Het, .Mem, .Vav, .Resh]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 50 ∧ verseTotal .Hebrew v1_177 = 3299 := ⟨rfl, rfl⟩

/-- Exodus 21:34 (Pym 34, 1842). -/
def v1_178 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Yod, .Shin, .Yod, .Bet],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Mem, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 34 ∧ verseTotal .Hebrew v1_178 = 1842 := ⟨rfl, rfl⟩

/-- Exodus 21:35 (Pym 61, 5523). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .PeFinal],
    [.Shin, .Vav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Vav, .Resh],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Mem, .Tav],
    [.Vav, .Mem, .Kaf, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Shin, .Vav, .Resh],
    [.He, .Het, .Yod],
    [.Vav, .Het, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tav],
    [.Yod, .Het, .Tsadi, .Vav, .NunFinal]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 61 ∧ verseTotal .Hebrew v1_179 = 5523 := ⟨rfl, rfl⟩

/-- Exodus 21:36 (Pym 67, 5785). -/
def v1_180 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Shin, .Vav, .Resh],
    [.Nun, .Gimel, .Het],
    [.He, .Vav, .Alef],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Resh, .Nun, .Vav],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Shin, .Vav, .Resh],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .He, .Mem, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 67 ∧ verseTotal .Hebrew v1_180 = 5785 := ⟨rfl, rfl⟩

/-- Exodus 21:37 (Pym 59, 5420). -/
def v1_181 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Gimel, .Nun, .Bet],
    [.Alef, .Yod, .Shin],
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Shin, .He],
    [.Vav, .Tet, .Bet, .Het, .Vav],
    [.Alef, .Vav],
    [.Mem, .Kaf, .Resh, .Vav],
    [.Het, .Mem, .Shin, .He],
    [.Bet, .Qof, .Resh],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .Vav, .Resh],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Tsadi, .Alef, .NunFinal],
    [.Tav, .Het, .Tav],
    [.He, .Shin, .He]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 59 ∧ verseTotal .Hebrew v1_181 = 5420 := ⟨rfl, rfl⟩

/-- Exodus 22:1 (Pym 32, 1965). -/
def v1_182 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Mem, .Het, .Tav, .Resh, .Tav],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Nun, .Bet],
    [.Vav, .He, .Kaf, .He],
    [.Vav, .Mem, .Tav],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Dalet, .Mem, .Yod, .MemFinal]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 32 ∧ verseTotal .Hebrew v1_182 = 1965 := ⟨rfl, rfl⟩

/-- Exodus 22:2 (Pym 45, 2819). -/
def v1_183 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Zayin, .Resh, .Het, .He],
    [.He, .Shin, .Mem, .Shin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Nun, .Mem, .Kaf, .Resh],
    [.Bet, .Gimel, .Nun, .Bet, .Tav, .Vav]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 45 ∧ verseTotal .Hebrew v1_183 = 2819 := ⟨rfl, rfl⟩

/-- Exodus 22:3 (Pym 45, 2896). -/
def v1_184 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Mem, .Tsadi, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Bet, .Yod, .Dalet, .Vav],
    [.He, .Gimel, .Nun, .Bet, .He],
    [.Mem, .Shin, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Het, .Mem, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.Shin, .He],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 45 ∧ verseTotal .Hebrew v1_184 = 2896 := ⟨rfl, rfl⟩

/-- Exodus 22:4 (Pym 60, 4118). -/
def v1_185 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Bet, .Ayin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Shin, .Dalet, .He],
    [.Alef, .Vav],
    [.Kaf, .Resh, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Bet, .Ayin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Het, .Resh],
    [.Mem, .Yod, .Tet, .Bet],
    [.Shin, .Dalet, .He, .Vav],
    [.Vav, .Mem, .Yod, .Tet, .Bet],
    [.Kaf, .Resh, .Mem, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 60 ∧ verseTotal .Hebrew v1_185 = 4118 := ⟨rfl, rfl⟩

/-- Exodus 22:5 (Pym 56, 3856). -/
def v1_186 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Shin],
    [.Vav, .Mem, .Tsadi, .Alef, .He],
    [.Qof, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Alef, .Kaf, .Lamed],
    [.Gimel, .Dalet, .Yod, .Shin],
    [.Alef, .Vav],
    [.He, .Qof, .Mem, .He],
    [.Alef, .Vav],
    [.He, .Shin, .Dalet, .He],
    [.Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.He, .Mem, .Bet, .Ayin, .Resh],
    [.Alef, .Tav],
    [.He, .Bet, .Ayin, .Resh, .He]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 56 ∧ verseTotal .Hebrew v1_186 = 3856 := ⟨rfl, rfl⟩

/-- Exodus 22:6 (Pym 57, 3801). -/
def v1_187 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Alef, .Vav],
    [.Kaf, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Vav, .Gimel, .Nun, .Bet],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Nun, .Bet],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 57 ∧ verseTotal .Hebrew v1_187 = 3801 := ⟨rfl, rfl⟩

/-- Exodus 22:7 (Pym 52, 2476). -/
def v1_188 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Gimel, .Nun, .Bet],
    [.Vav, .Nun, .Qof, .Resh, .Bet],
    [.Bet, .Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Resh, .Ayin, .He, .Vav]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 52 ∧ verseTotal .Hebrew v1_188 = 2476 := ⟨rfl, rfl⟩

/-- Exodus 22:8 (Pym 99, 6721). -/
def v1_189 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Pe, .Shin, .Ayin],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Het, .Mem, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .He],
    [.Ayin, .Lamed],
    [.Shin, .Lamed, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Bet, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Zayin, .He],
    [.Ayin, .Dalet],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Bet, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He, .Vav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 99 ∧ verseTotal .Hebrew v1_189 = 6721 := ⟨rfl, rfl⟩

/-- Exodus 22:9 (Pym 59, 4506). -/
def v1_190 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Vav],
    [.Shin, .Vav, .Resh],
    [.Alef, .Vav],
    [.Shin, .He],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Vav, .Mem, .Tav],
    [.Alef, .Vav],
    [.Nun, .Shin, .Bet, .Resh],
    [.Alef, .Vav],
    [.Nun, .Shin, .Bet, .He],
    [.Alef, .Yod, .NunFinal],
    [.Resh, .Alef, .He]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 59 ∧ verseTotal .Hebrew v1_190 = 4506 := ⟨rfl, rfl⟩

/-- Exodus 22:10 (Pym 56, 3568). -/
def v1_191 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Lamed, .Qof, .Het],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 56 ∧ verseTotal .Hebrew v1_191 = 3568 := ⟨rfl, rfl⟩

/-- Exodus 22:11 (Pym 24, 851). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Gimel, .Nun, .Bet],
    [.Yod, .Gimel, .Nun, .Bet],
    [.Mem, .Ayin, .Mem, .Vav],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 24 ∧ verseTotal .Hebrew v1_192 = 851 := ⟨rfl, rfl⟩

/-- Exodus 22:12 (Pym 27, 1437). -/
def v1_193 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tet, .Resh, .PeFinal],
    [.Yod, .Tet, .Resh, .PeFinal],
    [.Yod, .Bet, .Alef, .He, .Vav],
    [.Ayin, .Dalet],
    [.He, .Tet, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 27 ∧ verseTotal .Hebrew v1_193 = 1437 := ⟨rfl, rfl⟩

/-- Exodus 22:13 (Pym 44, 3169). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Shin, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .MemFinal],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Nun, .Shin, .Bet, .Resh],
    [.Alef, .Vav],
    [.Mem, .Tav],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Mem, .Vav],
    [.Shin, .Lamed, .MemFinal],
    [.Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 44 ∧ verseTotal .Hebrew v1_194 = 3169 := ⟨rfl, rfl⟩

/-- Exodus 22:14 (Pym 32, 1800). -/
def v1_195 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .MemFinal],
    [.Alef, .MemFinal],
    [.Shin, .Kaf, .Yod, .Resh],
    [.He, .Vav, .Alef],
    [.Bet, .Alef],
    [.Bet, .Shin, .Kaf, .Resh, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 32 ∧ verseTotal .Hebrew v1_195 = 1800 := ⟨rfl, rfl⟩

/-- Exodus 22:15 (Pym 46, 3693). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Pe, .Tav, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Shin, .He],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Mem, .He, .Resh],
    [.Yod, .Mem, .He, .Resh, .Nun, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 46 ∧ verseTotal .Hebrew v1_196 = 3693 := ⟨rfl, rfl⟩

/-- Exodus 22:16 (Pym 36, 2830). -/
def v1_197 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Mem, .Alef, .NunFinal],
    [.Yod, .Mem, .Alef, .NunFinal],
    [.Alef, .Bet, .Yod, .He],
    [.Lamed, .Tav, .Tav, .He],
    [.Lamed, .Vav],
    [.Kaf, .Samekh, .PeFinal],
    [.Yod, .Shin, .Qof, .Lamed],
    [.Kaf, .Mem, .He, .Resh],
    [.He, .Bet, .Tav, .Vav, .Lamed, .Tav]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 36 ∧ verseTotal .Hebrew v1_197 = 2830 := ⟨rfl, rfl⟩

/-- Exodus 22:17 (Pym 11, 899). -/
def v1_198 : VerseOf .Hebrew := [
    [.Mem, .Kaf, .Shin, .Pe, .He],
    [.Lamed, .Alef],
    [.Tav, .Het, .Yod, .He]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 11 ∧ verseTotal .Hebrew v1_198 = 899 := ⟨rfl, rfl⟩

/-- Exodus 22:18 (Pym 18, 1436). -/
def v1_199 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Bet, .He, .Mem, .He],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 18 ∧ verseTotal .Hebrew v1_199 = 1436 := ⟨rfl, rfl⟩

/-- Exodus 22:19 (Pym 26, 931). -/
def v1_200 : VerseOf .Hebrew := [
    [.Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Het, .Resh, .MemFinal],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 26 ∧ verseTotal .Hebrew v1_200 = 931 := ⟨rfl, rfl⟩

/-- Exodus 22:20 (Pym 38, 2743). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Lamed, .Het, .Tsadi, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 38 ∧ verseTotal .Hebrew v1_201 = 2743 := ⟨rfl, rfl⟩

/-- Exodus 22:21 (Pym 19, 1245). -/
def v1_202 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Yod, .Tav, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .Vav, .NunFinal]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 19 ∧ verseTotal .Hebrew v1_202 = 1245 := ⟨rfl, rfl⟩

/-- Exodus 22:22 (Pym 38, 3227). -/
def v1_203 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Ayin, .Nun, .He],
    [.Tav, .Ayin, .Nun, .He],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tsadi, .Ayin, .Qof],
    [.Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Tsadi, .Ayin, .Qof, .Tav, .Vav]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 38 ∧ verseTotal .Hebrew v1_203 = 3227 := ⟨rfl, rfl⟩

/-- Exodus 22:23 (Pym 47, 3209). -/
def v1_204 : VerseOf .Hebrew := [
    [.Vav, .Het, .Resh, .He],
    [.Alef, .Pe, .Yod],
    [.Vav, .He, .Resh, .Gimel, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .He, .Yod, .Vav],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Mem, .Nun, .Vav, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 47 ∧ verseTotal .Hebrew v1_204 = 3209 := ⟨rfl, rfl⟩

/-- Exodus 22:24 (Pym 50, 4014). -/
def v1_205 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Tav, .Lamed, .Vav, .He],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Kaf, .Nun, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .Mem, .Vav, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Nun, .Shin, .KafFinal]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 50 ∧ verseTotal .Hebrew v1_205 = 4014 := ⟨rfl, rfl⟩

/-- Exodus 22:25 (Pym 32, 3107). -/
def v1_206 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Bet, .Lamed],
    [.Tav, .Het, .Bet, .Lamed],
    [.Shin, .Lamed, .Mem, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Tav, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 32 ∧ verseTotal .Hebrew v1_206 = 3107 := ⟨rfl, rfl⟩

/-- Exodus 22:26 (Pym 61, 3445). -/
def v1_207 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Kaf, .Samekh, .Vav, .Tav, .He],
    [.Lamed, .Bet, .Dalet, .He],
    [.He, .Vav, .Alef],
    [.Shin, .Mem, .Lamed, .Tav, .Vav],
    [.Lamed, .Ayin, .Resh, .Vav],
    [.Bet, .Mem, .He],
    [.Yod, .Shin, .Kaf, .Bet],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Het, .Nun, .Vav, .NunFinal],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 61 ∧ verseTotal .Hebrew v1_207 = 3445 := ⟨rfl, rfl⟩

/-- Exodus 22:27 (Pym 25, 1808). -/
def v1_208 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Lamed, .Lamed],
    [.Vav, .Nun, .Shin, .Yod, .Alef],
    [.Bet, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Resh]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 25 ∧ verseTotal .Hebrew v1_208 = 1808 := ⟨rfl, rfl⟩

/-- Exodus 22:28 (Pym 29, 2471). -/
def v1_209 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Alef, .Tav, .KafFinal],
    [.Vav, .Dalet, .Mem, .Ayin, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Het, .Resh],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 29 ∧ verseTotal .Hebrew v1_209 = 2471 := ⟨rfl, rfl⟩

/-- Exodus 22:29 (Pym 48, 4014). -/
def v1_210 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Shin, .Resh, .KafFinal],
    [.Lamed, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Alef, .Mem, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Nun, .Yod],
    [.Tav, .Tav, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 48 ∧ verseTotal .Hebrew v1_210 = 4014 := ⟨rfl, rfl⟩

/-- Exodus 22:30 (Pym 47, 4178). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Tav, .He, .Yod, .Vav, .NunFinal],
    [.Lamed, .Yod],
    [.Vav, .Bet, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Tet, .Resh, .Pe, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Tav, .Shin, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 47 ∧ verseTotal .Hebrew v1_211 = 4178 := ⟨rfl, rfl⟩

/-- Exodus 23:1 (Pym 33, 3921). -/
def v1_212 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Shin, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Lamed, .He, .Yod, .Tav],
    [.Ayin, .Dalet],
    [.Het, .Mem, .Samekh]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 33 ∧ verseTotal .Hebrew v1_212 = 3921 := ⟨rfl, rfl⟩

/-- Exodus 23:2 (Pym 45, 3890). -/
def v1_213 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Resh, .Ayin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Nun, .He],
    [.Ayin, .Lamed],
    [.Resh, .Bet],
    [.Lamed, .Nun, .Tet, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .He, .Tet, .Tav]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 45 ∧ verseTotal .Hebrew v1_213 = 3890 := ⟨rfl, rfl⟩

/-- Exodus 23:3 (Pym 14, 900). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .He, .Dalet, .Resh],
    [.Bet, .Resh, .Yod, .Bet, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 14 ∧ verseTotal .Hebrew v1_214 = 900 := ⟨rfl, rfl⟩

/-- Exodus 23:4 (Pym 33, 2969). -/
def v1_215 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Pe, .Gimel, .Ayin],
    [.Shin, .Vav, .Resh],
    [.Alef, .Yod, .Bet, .KafFinal],
    [.Alef, .Vav],
    [.Het, .Mem, .Resh, .Vav],
    [.Tav, .Ayin, .He],
    [.He, .Shin, .Bet],
    [.Tav, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 33 ∧ verseTotal .Hebrew v1_215 = 2969 := ⟨rfl, rfl⟩

/-- Exodus 23:5 (Pym 45, 3985). -/
def v1_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Resh, .Alef, .He],
    [.Het, .Mem, .Vav, .Resh],
    [.Shin, .Nun, .Alef, .KafFinal],
    [.Resh, .Bet, .TsadiFinal],
    [.Tav, .Het, .Tav],
    [.Mem, .Shin, .Alef, .Vav],
    [.Vav, .Het, .Dalet, .Lamed, .Tav],
    [.Mem, .Ayin, .Zayin, .Bet],
    [.Lamed, .Vav],
    [.Ayin, .Zayin, .Bet],
    [.Tav, .Ayin, .Zayin, .Bet],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 45 ∧ verseTotal .Hebrew v1_216 = 3985 := ⟨rfl, rfl⟩

/-- Exodus 23:6 (Pym 19, 1177). -/
def v1_217 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Tet, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Alef, .Bet, .Yod, .Nun, .KafFinal],
    [.Bet, .Resh, .Yod, .Bet, .Vav]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 19 ∧ verseTotal .Hebrew v1_217 = 1177 := ⟨rfl, rfl⟩

/-- Exodus 23:7 (Pym 38, 3405). -/
def v1_218 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Bet, .Resh],
    [.Shin, .Qof, .Resh],
    [.Tav, .Resh, .Het, .Qof],
    [.Vav, .Nun, .Qof, .Yod],
    [.Vav, .Tsadi, .Dalet, .Yod, .Qof],
    [.Alef, .Lamed],
    [.Tav, .He, .Resh, .Gimel],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Dalet, .Yod, .Qof],
    [.Resh, .Shin, .Ayin]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 38 ∧ verseTotal .Hebrew v1_218 = 3405 := ⟨rfl, rfl⟩

/-- Exodus 23:8 (Pym 39, 2384). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Het, .Dalet],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Kaf, .Yod],
    [.He, .Shin, .Het, .Dalet],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Pe, .Qof, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Lamed, .PeFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof, .Yod, .MemFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 39 ∧ verseTotal .Hebrew v1_219 = 2384 := ⟨rfl, rfl⟩

/-- Exodus 23:9 (Pym 46, 4199). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Het, .TsadiFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin],
    [.He, .Gimel, .Resh],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 46 ∧ verseTotal .Hebrew v1_220 = 4199 := ⟨rfl, rfl⟩

/-- Exodus 23:10 (Pym 30, 4157). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Tav],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .He]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 30 ∧ verseTotal .Hebrew v1_221 = 4157 := ⟨rfl, rfl⟩

/-- Exodus 23:11 (Pym 64, 6094). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Yod, .Ayin, .Tav],
    [.Tav, .Shin, .Mem, .Tet, .Nun, .He],
    [.Vav, .Nun, .Tet, .Shin, .Tav, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Bet, .Yod, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Yod, .Tav, .Resh, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Resh, .Mem, .KafFinal],
    [.Lamed, .Zayin, .Yod, .Tav, .KafFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 64 ∧ verseTotal .Hebrew v1_222 = 6094 := ⟨rfl, rfl⟩

/-- Exodus 23:12 (Pym 63, 6115). -/
def v1_223 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Shin, .Bet, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Nun, .Vav, .Het],
    [.Shin, .Vav, .Resh, .KafFinal],
    [.Vav, .Het, .Mem, .Resh, .KafFinal],
    [.Vav, .Yod, .Nun, .Pe, .Shin],
    [.Bet, .NunFinal],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .He, .Gimel, .Resh]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 63 ∧ verseTotal .Hebrew v1_223 = 6115 := ⟨rfl, rfl⟩

/-- Exodus 23:13 (Pym 54, 4283). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Vav, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Kaf, .Yod, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Lamed],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 54 ∧ verseTotal .Hebrew v1_224 = 4283 := ⟨rfl, rfl⟩

/-- Exodus 23:14 (Pym 17, 1721). -/
def v1_225 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin],
    [.Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Tav, .Het, .Gimel],
    [.Lamed, .Yod],
    [.Bet, .Shin, .Nun, .He]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 17 ∧ verseTotal .Hebrew v1_225 = 1721 := ⟨rfl, rfl⟩

/-- Exodus 23:15 (Pym 79, 6984). -/
def v1_226 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Tav, .Shin, .Mem, .Resh],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .KafFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet],
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Pe, .Nun, .Yod],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 79 ∧ verseTotal .Hebrew v1_226 = 6984 := ⟨rfl, rfl⟩

/-- Exodus 23:16 (Pym 62, 5013). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Het, .Gimel],
    [.He, .Qof, .Tsadi, .Yod, .Resh],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Het, .Gimel],
    [.He, .Alef, .Samekh, .PeFinal],
    [.Bet, .Tsadi, .Alef, .Tav],
    [.He, .Shin, .Nun, .He],
    [.Bet, .Alef, .Samekh, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 62 ∧ verseTotal .Hebrew v1_227 = 5013 := ⟨rfl, rfl⟩

/-- Exodus 23:17 (Pym 36, 2003). -/
def v1_228 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Vav, .Resh, .KafFinal],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 36 ∧ verseTotal .Hebrew v1_228 = 2003 := ⟨rfl, rfl⟩

/-- Exodus 23:18 (Pym 35, 1331). -/
def v1_229 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Bet, .Het],
    [.Ayin, .Lamed],
    [.Het, .Mem, .TsadiFinal],
    [.Dalet, .MemFinal],
    [.Zayin, .Bet, .Het, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Het, .Lamed, .Bet],
    [.Het, .Gimel, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 35 ∧ verseTotal .Hebrew v1_229 = 1331 := ⟨rfl, rfl⟩

/-- Exodus 23:19 (Pym 47, 3400). -/
def v1_230 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Bet, .Kaf, .Vav, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Tav, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Lamed],
    [.Gimel, .Dalet, .Yod],
    [.Bet, .Het, .Lamed, .Bet],
    [.Alef, .Mem, .Vav]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 47 ∧ verseTotal .Hebrew v1_230 = 3400 := ⟨rfl, rfl⟩

/-- Exodus 23:20 (Pym 50, 2858). -/
def v1_231 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .He, .Bet, .Yod, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Nun, .Tav, .Yod]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 50 ∧ verseTotal .Hebrew v1_231 = 2858 := ⟨rfl, rfl⟩

/-- Exodus 23:21 (Pym 47, 3566). -/
def v1_232 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Resh],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Lamed, .Pe, .Shin, .Ayin, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 47 ∧ verseTotal .Hebrew v1_232 = 3566 := ⟨rfl, rfl⟩

/-- Exodus 23:22 (Pym 54, 5473). -/
def v1_233 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Yod, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Tsadi, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Resh, .Resh, .Yod, .KafFinal]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 54 ∧ verseTotal .Hebrew v1_233 = 5473 := ⟨rfl, rfl⟩

/-- Exodus 23:23 (Pym 65, 2247). -/
def v1_234 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Lamed, .KafFinal],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Bet, .Yod, .Alef, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Vav, .He, .Kaf, .Het, .Dalet, .Tav, .Yod, .Vav]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 65 ∧ verseTotal .Hebrew v1_234 = 2247 := ⟨rfl, rfl⟩

/-- Exodus 23:24 (Pym 62, 6118). -/
def v1_235 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Mem, .Ayin, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Resh, .Samekh],
    [.Tav, .He, .Resh, .Samekh, .MemFinal],
    [.Vav, .Shin, .Bet, .Resh],
    [.Tav, .Shin, .Bet, .Resh],
    [.Mem, .Tsadi, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 62 ∧ verseTotal .Hebrew v1_235 = 6118 := ⟨rfl, rfl⟩

/-- Exodus 23:25 (Pym 51, 3435). -/
def v1_236 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Het, .Mem, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod, .Mem, .Yod, .KafFinal],
    [.Vav, .He, .Samekh, .Resh, .Tav, .Yod],
    [.Mem, .Het, .Lamed, .He],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 51 ∧ verseTotal .Hebrew v1_236 = 3435 := ⟨rfl, rfl⟩

/-- Exodus 23:26 (Pym 35, 2473). -/
def v1_237 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Shin, .Kaf, .Lamed, .He],
    [.Vav, .Ayin, .Qof, .Resh, .He],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Alef, .Mem, .Lamed, .Alef]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 35 ∧ verseTotal .Hebrew v1_237 = 2473 := ⟨rfl, rfl⟩

/-- Exodus 23:27 (Pym 58, 5140). -/
def v1_238 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Alef, .Yod, .Mem, .Tav, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Alef],
    [.Bet, .He, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Resh, .PeFinal]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 58 ∧ verseTotal .Hebrew v1_238 = 5140 := ⟨rfl, rfl⟩

/-- Exodus 23:28 (Pym 50, 4325). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Tsadi, .Resh, .Ayin, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Gimel, .Resh, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Het, .Vav, .Yod],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tav, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 50 ∧ verseTotal .Hebrew v1_239 = 4325 := ⟨rfl, rfl⟩

/-- Exodus 23:29 (Pym 49, 3863). -/
def v1_240 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Gimel, .Resh, .Shin, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Pe, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Resh, .Bet, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 49 ∧ verseTotal .Hebrew v1_240 = 3863 := ⟨rfl, rfl⟩

/-- Exodus 23:30 (Pym 37, 3449). -/
def v1_241 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Tet],
    [.Mem, .Ayin, .Tet],
    [.Alef, .Gimel, .Resh, .Shin, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Resh, .He],
    [.Vav, .Nun, .Het, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 37 ∧ verseTotal .Hebrew v1_241 = 3449 := ⟨rfl, rfl⟩

/-- Exodus 23:31 (Pym 71, 5755). -/
def v1_242 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Lamed, .KafFinal],
    [.Mem, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.He, .Nun, .He, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Gimel, .Resh, .Shin, .Tav, .Mem, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 71 ∧ verseTotal .Hebrew v1_242 = 5755 := ⟨rfl, rfl⟩

/-- Exodus 23:32 (Pym 21, 1865). -/
def v1_243 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 21 ∧ verseTotal .Hebrew v1_243 = 1865 := ⟨rfl, rfl⟩

/-- Exodus 23:33 (Pym 51, 2881). -/
def v1_244 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Pe, .NunFinal],
    [.Yod, .Het, .Tet, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Vav, .Qof, .Shin]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 51 ∧ verseTotal .Hebrew v1_244 = 2881 := ⟨rfl, rfl⟩

/-- Exodus 24:1 (Pym 65, 4239). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav, .MemFinal],
    [.Mem, .Resh, .Het, .Qof]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 65 ∧ verseTotal .Hebrew v1_245 = 4239 := ⟨rfl, rfl⟩

/-- Exodus 24:2 (Pym 39, 1588). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Shin],
    [.Mem, .Shin, .He],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin, .Vav],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 39 ∧ verseTotal .Hebrew v1_246 = 1588 := ⟨rfl, rfl⟩

/-- Exodus 24:3 (Pym 82, 4676). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 82 ∧ verseTotal .Hebrew v1_247 = 4676 := ⟨rfl, rfl⟩

/-- Exodus 24:4 (Pym 73, 6629). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Tav, .Het, .Tav],
    [.He, .He, .Resh],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Mem, .Tsadi, .Bet, .He],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 73 ∧ verseTotal .Hebrew v1_248 = 6629 := ⟨rfl, rfl⟩

/-- Exodus 24:5 (Pym 52, 3222). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Nun, .Ayin, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Tav],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Pe, .Resh, .Yod, .MemFinal]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 52 ∧ verseTotal .Hebrew v1_249 = 3222 := ⟨rfl, rfl⟩

/-- Exodus 24:6 (Pym 39, 2070). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Het, .Tsadi, .Yod],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Bet, .Alef, .Gimel, .Nun, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Dalet, .MemFinal],
    [.Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 39 ∧ verseTotal .Hebrew v1_250 = 2070 := ⟨rfl, rfl⟩

/-- Exodus 24:7 (Pym 52, 3520). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Samekh, .Pe, .Resh],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Vav, .Nun, .Shin, .Mem, .Ayin]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 52 ∧ verseTotal .Hebrew v1_251 = 3520 := ⟨rfl, rfl⟩

/-- Exodus 24:8 (Pym 65, 4204). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Dalet, .MemFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 65 ∧ verseTotal .Hebrew v1_252 = 4204 := ⟨rfl, rfl⟩

/-- Exodus 24:9 (Pym 38, 1986). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 38 ∧ verseTotal .Hebrew v1_253 = 1986 := ⟨rfl, rfl⟩

/-- Exodus 24:10 (Pym 53, 4411). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .Het, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Tav],
    [.He, .Samekh, .Pe, .Yod, .Resh],
    [.Vav, .Kaf, .Ayin, .Tsadi, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Tet, .He, .Resh]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 53 ∧ verseTotal .Hebrew v1_254 = 4411 := ⟨rfl, rfl⟩

/-- Exodus 24:11 (Pym 48, 2494). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Alef, .Tsadi, .Yod, .Lamed, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 48 ∧ verseTotal .Hebrew v1_255 = 2494 := ⟨rfl, rfl⟩

/-- Exodus 24:12 (Pym 72, 5583). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .He, .Resh, .He],
    [.Vav, .He, .Yod, .He],
    [.Shin, .MemFinal],
    [.Vav, .Alef, .Tav, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Lamed, .Het, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Vav, .He, .Tav, .Vav, .Resh, .He],
    [.Vav, .He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet, .Tav, .Yod],
    [.Lamed, .He, .Vav, .Resh, .Tav, .MemFinal]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 72 ∧ verseTotal .Hebrew v1_256 = 5583 := ⟨rfl, rfl⟩

/-- Exodus 24:13 (Pym 35, 2632). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 35 ∧ verseTotal .Hebrew v1_257 = 2632 := ⟨rfl, rfl⟩

/-- Exodus 24:14 (Pym 68, 3441). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Shin, .Bet, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Zayin, .He],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Het, .Vav, .Resh],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Mem, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Yod, .Gimel, .Shin],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 68 ∧ verseTotal .Hebrew v1_258 = 3441 := ⟨rfl, rfl⟩

/-- Exodus 24:15 (Pym 25, 1584). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .He, .Resh],
    [.Vav, .Yod, .Kaf, .Samekh],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Alef, .Tav],
    [.He, .He, .Resh]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 25 ∧ verseTotal .Hebrew v1_259 = 1584 := ⟨rfl, rfl⟩

/-- Exodus 24:16 (Pym 66, 4050). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Samekh, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Kaf, .Samekh, .He, .Vav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Nun, .NunFinal]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 66 ∧ verseTotal .Hebrew v1_260 = 4050 := ⟨rfl, rfl⟩

/-- Exodus 24:17 (Pym 40, 2568). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Resh, .Alef, .He],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .Tav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 40 ∧ verseTotal .Hebrew v1_261 = 2568 := ⟨rfl, rfl⟩

/-- Exodus 24:18 (Pym 54, 2690). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Lamed],
    [.He, .He, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Shin, .He],
    [.Bet, .He, .Resh],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 54 ∧ verseTotal .Hebrew v1_262 = 2690 := ⟨rfl, rfl⟩

/-- Exodus 25:1 (Pym 18, 895). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 18 ∧ verseTotal .Hebrew v1_263 = 895 := ⟨rfl, rfl⟩

/-- Exodus 25:2 (Pym 56, 5045). -/
def v1_264 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Lamed, .Yod],
    [.Tav, .Resh, .Vav, .Mem, .He],
    [.Mem, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Nun, .Vav],
    [.Lamed, .Bet, .Vav],
    [.Tav, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Tav, .Resh, .Vav, .Mem, .Tav, .Yod]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 56 ∧ verseTotal .Hebrew v1_264 = 5045 := ⟨rfl, rfl⟩

/-- Exodus 25:3 (Pym 33, 3510). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.He, .Tav, .Resh, .Vav, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Het, .Vav],
    [.Mem, .Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Het, .Shin, .Tav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 33 ∧ verseTotal .Hebrew v1_265 = 3510 := ⟨rfl, rfl⟩

/-- Exodus 25:4 (Pym 28, 3167). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Vav, .Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 28 ∧ verseTotal .Hebrew v1_266 = 3167 := ⟨rfl, rfl⟩

/-- Exodus 25:5 (Pym 31, 2861). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Tav],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Resh, .Tav],
    [.Tav, .Het, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 31 ∧ verseTotal .Hebrew v1_267 = 2861 := ⟨rfl, rfl⟩

/-- Exodus 25:6 (Pym 32, 2731). -/
def v1_268 : VerseOf .Hebrew := [
    [.Shin, .Mem, .NunFinal],
    [.Lamed, .Mem, .Alef, .Resh],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .NunFinal],
    [.He, .Mem, .Shin, .Het, .He],
    [.Vav, .Lamed, .Qof, .Tet, .Resh, .Tav],
    [.He, .Samekh, .Mem, .Yod, .MemFinal]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 32 ∧ verseTotal .Hebrew v1_268 = 2731 := ⟨rfl, rfl⟩

/-- Exodus 25:7 (Pym 26, 1107). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Nun, .Yod],
    [.Shin, .He, .MemFinal],
    [.Vav, .Alef, .Bet, .Nun, .Yod],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Pe, .Dalet],
    [.Vav, .Lamed, .Het, .Shin, .NunFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 26 ∧ verseTotal .Hebrew v1_269 = 1107 := ⟨rfl, rfl⟩

/-- Exodus 25:8 (Pym 21, 2120). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav],
    [.Lamed, .Yod],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Vav, .Shin, .Kaf, .Nun, .Tav, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 21 ∧ verseTotal .Hebrew v1_270 = 2120 := ⟨rfl, rfl⟩

/-- Exodus 25:9 (Pym 50, 5220). -/
def v1_271 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Resh, .Alef, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Bet, .Nun, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .Vav]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 50 ∧ verseTotal .Hebrew v1_271 = 5220 := ⟨rfl, rfl⟩

/-- Exodus 25:10 (Pym 52, 3094). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 52 ∧ verseTotal .Hebrew v1_272 = 3094 := ⟨rfl, rfl⟩

/-- Exodus 25:11 (Pym 47, 3652). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Het, .Vav, .TsadiFinal],
    [.Tav, .Tsadi, .Pe, .Nun, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 47 ∧ verseTotal .Hebrew v1_273 = 3652 := ⟨rfl, rfl⟩

/-- Exodus 25:12 (Pym 72, 7415). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Vav],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Vav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 72 ∧ verseTotal .Hebrew v1_274 = 7415 := ⟨rfl, rfl⟩

/-- Exodus 25:13 (Pym 26, 2372). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Dalet, .Yod],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 26 ∧ verseTotal .Hebrew v1_275 = 2372 := ⟨rfl, rfl⟩

/-- Exodus 25:14 (Pym 40, 3740). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Bet, .He, .MemFinal]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 40 ∧ verseTotal .Hebrew v1_276 = 3740 := ⟨rfl, rfl⟩

/-- Exodus 25:15 (Pym 28, 1274). -/
def v1_277 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Resh, .NunFinal],
    [.Yod, .He, .Yod, .Vav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 28 ∧ verseTotal .Hebrew v1_277 = 1274 := ⟨rfl, rfl⟩

/-- Exodus 25:16 (Pym 26, 3036). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 26 ∧ verseTotal .Hebrew v1_278 = 3036 := ⟨rfl, rfl⟩

/-- Exodus 25:17 (Pym 41, 2932). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Pe, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Alef, .Resh, .Kaf, .He],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Resh, .Het, .Bet, .He]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 41 ∧ verseTotal .Hebrew v1_279 = 2932 := ⟨rfl, rfl⟩

/-- Exodus 25:18 (Pym 41, 4834). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Mem, .Qof, .Shin, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 41 ∧ verseTotal .Hebrew v1_280 = 4834 := ⟨rfl, rfl⟩

/-- Exodus 25:19 (Pym 63, 4764). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .Kaf, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Dalet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Mem, .Zayin, .He],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 63 ∧ verseTotal .Hebrew v1_281 = 4764 := ⟨rfl, rfl⟩

/-- Exodus 25:20 (Pym 78, 4173). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Pe, .Resh, .Shin, .Yod],
    [.Kaf, .Nun, .Pe, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Samekh, .Kaf, .Kaf, .Yod, .MemFinal],
    [.Bet, .Kaf, .Nun, .Pe, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Vav, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Yod, .He, .Yod, .Vav],
    [.Pe, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 78 ∧ verseTotal .Hebrew v1_282 = 4173 := ⟨rfl, rfl⟩

/-- Exodus 25:21 (Pym 49, 5569). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Lamed],
    [.He, .Alef, .Resh, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 49 ∧ verseTotal .Hebrew v1_283 = 5569 := ⟨rfl, rfl⟩

/-- Exodus 25:22 (Pym 78, 7009). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Vav, .Ayin, .Dalet, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Shin, .Nun, .Yod],
    [.He, .Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .He],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 78 ∧ verseTotal .Hebrew v1_284 = 7009 := ⟨rfl, rfl⟩

/-- Exodus 25:23 (Pym 45, 3401). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Shin, .Lamed, .Het, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Alef, .Mem, .Tav, .Yod, .MemFinal],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 45 ∧ verseTotal .Hebrew v1_285 = 3401 := ⟨rfl, rfl⟩

/-- Exodus 25:24 (Pym 31, 2344). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 31 ∧ verseTotal .Hebrew v1_286 = 2344 := ⟨rfl, rfl⟩

/-- Exodus 25:25 (Pym 40, 3516). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Tet, .Pe, .Het],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Zayin, .Resh],
    [.Zayin, .He, .Bet],
    [.Lamed, .Mem, .Samekh, .Gimel, .Resh, .Tav, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 40 ∧ verseTotal .Hebrew v1_287 = 3516 := ⟨rfl, rfl⟩

/-- Exodus 25:26 (Pym 52, 5245). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Pe, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Resh, .Bet, .Ayin],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 52 ∧ verseTotal .Hebrew v1_288 = 5245 := ⟨rfl, rfl⟩

/-- Exodus 25:27 (Pym 41, 4302). -/
def v1_289 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Mem, .Tav],
    [.He, .Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Lamed, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 41 ∧ verseTotal .Hebrew v1_289 = 4302 := ⟨rfl, rfl⟩

/-- Exodus 25:28 (Pym 43, 4011). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Nun, .Shin, .Alef],
    [.Bet, .MemFinal],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 43 ∧ verseTotal .Hebrew v1_290 = 4011 := ⟨rfl, rfl⟩

/-- Exodus 25:29 (Pym 55, 5642). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Qof, .Ayin, .Resh, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Pe, .Tav, .Yod, .Vav],
    [.Vav, .Qof, .Shin, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Nun, .Qof, .Yod, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Samekh, .KafFinal],
    [.Bet, .He, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 55 ∧ verseTotal .Hebrew v1_291 = 5642 := ⟨rfl, rfl⟩

/-- Exodus 25:30 (Pym 26, 2231). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Lamed, .Het, .MemFinal],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 26 ∧ verseTotal .Hebrew v1_292 = 2231 := ⟨rfl, rfl⟩

/-- Exodus 25:31 (Pym 64, 4922). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Nun, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Qof, .Shin, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.He, .Mem, .Nun, .Vav, .Resh, .He],
    [.Yod, .Resh, .Kaf, .He],
    [.Vav, .Qof, .Nun, .He],
    [.Gimel, .Bet, .Yod, .Ayin, .Yod, .He],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He],
    [.Vav, .Pe, .Resh, .Het, .Yod, .He],
    [.Mem, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 64 ∧ verseTotal .Hebrew v1_293 = 4922 := ⟨rfl, rfl⟩

/-- Exodus 25:32 (Pym 57, 3958). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin, .He],
    [.Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Dalet, .Yod, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Qof, .Nun, .Yod],
    [.Mem, .Nun, .Resh, .He],
    [.Mem, .Tsadi, .Dalet, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Qof, .Nun, .Yod],
    [.Mem, .Nun, .Resh, .He],
    [.Mem, .Tsadi, .Dalet, .He],
    [.He, .Shin, .Nun, .Yod]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 57 ∧ verseTotal .Hebrew v1_294 = 3958 := ⟨rfl, rfl⟩

/-- Exodus 25:33 (Pym 87, 6703). -/
def v1_295 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Shin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Kaf, .Pe, .Tav, .Resh],
    [.Vav, .Pe, .Resh, .Het],
    [.Vav, .Shin, .Lamed, .Shin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Qof, .Nun, .He],
    [.He, .Alef, .Het, .Dalet],
    [.Kaf, .Pe, .Tav, .Resh],
    [.Vav, .Pe, .Resh, .Het],
    [.Kaf, .NunFinal],
    [.Lamed, .Shin, .Shin, .Tav],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Resh, .He]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 87 ∧ verseTotal .Hebrew v1_295 = 6703 := ⟨rfl, rfl⟩

/-- Exodus 25:34 (Pym 34, 2224). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Mem, .Nun, .Resh, .He],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He],
    [.Vav, .Pe, .Resh, .Het, .Yod, .He]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 34 ∧ verseTotal .Hebrew v1_296 = 2224 := ⟨rfl, rfl⟩

/-- Exodus 25:35 (Pym 82, 8423). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Vav, .Kaf, .Pe, .Tav, .Resh],
    [.Tav, .Het, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .Shin, .Shin, .Tav],
    [.He, .Qof, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Nun, .Resh, .He]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 82 ∧ verseTotal .Hebrew v1_297 = 8423 := ⟨rfl, rfl⟩

/-- Exodus 25:36 (Pym 37, 2660). -/
def v1_298 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Tav, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Qof, .Nun, .Tav, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed, .He],
    [.Mem, .Qof, .Shin, .He],
    [.Alef, .Het, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 37 ∧ verseTotal .Hebrew v1_298 = 2660 := ⟨rfl, rfl⟩

/-- Exodus 25:37 (Pym 42, 4150). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Alef, .Tav],
    [.Nun, .Resh, .Tav, .Yod, .He],
    [.Vav, .He, .Alef, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Pe, .Nun, .Yod, .He]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 42 ∧ verseTotal .Hebrew v1_299 = 4150 := ⟨rfl, rfl⟩

/-- Exodus 25:38 (Pym 21, 1302). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Qof, .Het, .Yod, .He],
    [.Vav, .Mem, .Het, .Tav, .Tav, .Yod, .He],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 21 ∧ verseTotal .Hebrew v1_300 = 1302 := ⟨rfl, rfl⟩

/-- Exodus 25:39 (Pym 30, 1862). -/
def v1_301 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Resh],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Lamed, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 30 ∧ verseTotal .Hebrew v1_301 = 1862 := ⟨rfl, rfl⟩

/-- Exodus 25:40 (Pym 28, 2857). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Bet, .Tav, .Bet, .Nun, .Yod, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Resh, .Alef, .He],
    [.Bet, .He, .Resh]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 28 ∧ verseTotal .Hebrew v1_302 = 2857 := ⟨rfl, rfl⟩

/-- Exodus 26:1 (Pym 64, 8639). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Vav, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 64 ∧ verseTotal .Hebrew v1_303 = 8639 := ⟨rfl, rfl⟩

/-- Exodus 26:2 (Pym 64, 4488). -/
def v1_304 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Shin, .Mem, .Nun, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 64 ∧ verseTotal .Hebrew v1_304 = 4488 := ⟨rfl, rfl⟩

/-- Exodus 26:3 (Pym 49, 5284). -/
def v1_305 : VerseOf .Hebrew := [
    [.Het, .Mem, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Het, .Bet, .Resh, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He],
    [.Vav, .Het, .Mem, .Shin],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Het, .Bet, .Resh, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 49 ∧ verseTotal .Hebrew v1_305 = 5284 := ⟨rfl, rfl⟩

/-- Exodus 26:4 (Pym 72, 8154). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Qof, .Tsadi, .He],
    [.Bet, .Het, .Bet, .Resh, .Tav],
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Qof, .Yod, .Tsadi, .Vav, .Nun, .He],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 72 ∧ verseTotal .Hebrew v1_306 = 8154 := ⟨rfl, rfl⟩

/-- Exodus 26:5 (Pym 81, 8199). -/
def v1_307 : VerseOf .Hebrew := [
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Mem, .Qof, .Bet, .Yod, .Lamed, .Tav],
    [.He, .Lamed, .Lamed, .Alef, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 81 ∧ verseTotal .Hebrew v1_307 = 8199 := ⟨rfl, rfl⟩

/-- Exodus 26:6 (Pym 57, 4897). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Qof, .Resh, .Samekh, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Het, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He],
    [.Bet, .Qof, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 57 ∧ verseTotal .Hebrew v1_308 = 4897 := ⟨rfl, rfl⟩

/-- Exodus 26:7 (Pym 45, 5445). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Lamed, .Alef, .He, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 45 ∧ verseTotal .Hebrew v1_309 = 5445 := ⟨rfl, rfl⟩

/-- Exodus 26:8 (Pym 64, 5447). -/
def v1_310 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Bet, .Alef, .Mem, .He],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.Mem, .Dalet, .He],
    [.Alef, .Het, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Yod, .Resh, .Yod, .Ayin, .Tav]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 64 ∧ verseTotal .Hebrew v1_310 = 5447 := ⟨rfl, rfl⟩

/-- Exodus 26:9 (Pym 63, 6374). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Het, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Shin, .Shin],
    [.He, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.Lamed, .Bet, .Dalet],
    [.Vav, .Kaf, .Pe, .Lamed, .Tav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Shin, .Shin, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .He, .Lamed]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 63 ∧ verseTotal .Hebrew v1_311 = 6374 := ⟨rfl, rfl⟩

/-- Exodus 26:10 (Pym 71, 7536). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Alef, .Het, .Tav],
    [.He, .Qof, .Yod, .Tsadi, .Nun, .He],
    [.Bet, .Het, .Bet, .Resh, .Tav],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Lamed, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Het, .Bet, .Resh, .Tav],
    [.He, .Shin, .Nun, .Yod, .Tav]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 71 ∧ verseTotal .Hebrew v1_312 = 7536 := ⟨rfl, rfl⟩

/-- Exodus 26:11 (Pym 54, 5102). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Qof, .Resh, .Samekh, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Samekh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Lamed, .Alef, .Tav],
    [.Vav, .Het, .Bet, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .He, .Yod, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 54 ∧ verseTotal .Hebrew v1_313 = 5102 := ⟨rfl, rfl⟩

/-- Exodus 26:12 (Pym 47, 3535). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Resh, .Het],
    [.He, .Ayin, .Dalet, .PeFinal],
    [.Bet, .Yod, .Resh, .Yod, .Ayin, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Het, .Tsadi, .Yod],
    [.He, .Yod, .Resh, .Yod, .Ayin, .He],
    [.He, .Ayin, .Dalet, .Pe, .Tav],
    [.Tav, .Samekh, .Resh, .Het],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 47 ∧ verseTotal .Hebrew v1_314 = 3535 := ⟨rfl, rfl⟩

/-- Exodus 26:13 (Pym 63, 2877). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Mem, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .He, .Alef, .Mem, .He],
    [.Mem, .Zayin, .He],
    [.Bet, .Ayin, .Dalet, .PeFinal],
    [.Bet, .Alef, .Resh, .KafFinal],
    [.Yod, .Resh, .Yod, .Ayin, .Tav],
    [.He, .Alef, .He, .Lamed],
    [.Yod, .He, .Yod, .He],
    [.Samekh, .Resh, .Vav, .Het],
    [.Ayin, .Lamed],
    [.Tsadi, .Dalet, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Kaf, .Samekh, .Tav, .Vav]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 63 ∧ verseTotal .Hebrew v1_315 = 2877 := ⟨rfl, rfl⟩

/-- Exodus 26:14 (Pym 45, 3637). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Kaf, .Samekh, .He],
    [.Lamed, .Alef, .He, .Lamed],
    [.Ayin, .Resh, .Tav],
    [.Alef, .Yod, .Lamed, .MemFinal],
    [.Mem, .Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Kaf, .Samekh, .He],
    [.Ayin, .Resh, .Tav],
    [.Tav, .Het, .Shin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 45 ∧ verseTotal .Hebrew v1_316 = 3637 := ⟨rfl, rfl⟩

/-- Exodus 26:15 (Pym 30, 2975). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 30 ∧ verseTotal .Hebrew v1_317 = 2975 := ⟨rfl, rfl⟩

/-- Exodus 26:16 (Pym 37, 2893). -/
def v1_318 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.He, .Qof, .Resh, .Shin],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Alef, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 37 ∧ verseTotal .Hebrew v1_318 = 2893 := ⟨rfl, rfl⟩

/-- Exodus 26:17 (Pym 47, 5251). -/
def v1_319 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Vav, .Tav],
    [.Lamed, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Mem, .Shin, .Lamed, .Bet, .Tav],
    [.Alef, .Shin, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav, .He],
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Qof, .Resh, .Shin, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 47 ∧ verseTotal .Hebrew v1_319 = 5251 := ⟨rfl, rfl⟩

/-- Exodus 26:18 (Pym 39, 4578). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Shin],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet, .He],
    [.Tav, .Yod, .Mem, .Nun, .He]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 39 ∧ verseTotal .Hebrew v1_320 = 4578 := ⟨rfl, rfl⟩

/-- Exodus 26:19 (Pym 87, 9500). -/
def v1_321 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Qof, .Resh, .Shin],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Tav, .Yod, .Vav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Tav, .Yod],
    [.Yod, .Dalet, .Tav, .Yod, .Vav]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 87 ∧ verseTotal .Hebrew v1_321 = 9500 := ⟨rfl, rfl⟩

/-- Exodus 26:20 (Pym 31, 3363). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .Shin]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 31 ∧ verseTotal .Hebrew v1_322 = 3363 := ⟨rfl, rfl⟩

/-- Exodus 26:21 (Pym 55, 4397). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 55 ∧ verseTotal .Hebrew v1_323 = 4397 := ⟨rfl, rfl⟩

/-- Exodus 26:22 (Pym 27, 3176). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Resh, .Kaf, .Tav, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Shin, .Shin, .He],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 27 ∧ verseTotal .Hebrew v1_324 = 3176 := ⟨rfl, rfl⟩

/-- Exodus 26:23 (Pym 31, 3618). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Yod],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Mem, .Qof, .Tsadi, .Ayin, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Bet, .Yod, .Resh, .Kaf, .Tav, .Yod, .MemFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 31 ∧ verseTotal .Hebrew v1_325 = 3618 := ⟨rfl, rfl⟩

/-- Exodus 26:24 (Pym 71, 4406). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Tav, .Alef, .Mem, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Vav, .Yod, .Het, .Dalet, .Vav],
    [.Yod, .He, .Yod, .Vav],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Het, .Tav],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Shin, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Mem, .Qof, .Tsadi, .Ayin, .Tav],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 71 ∧ verseTotal .Hebrew v1_326 = 4406 := ⟨rfl, rfl⟩

/-- Exodus 26:25 (Pym 73, 6426). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Mem, .Nun, .He],
    [.Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Shin, .Shin, .He],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Shin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Shin],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 73 ∧ verseTotal .Hebrew v1_327 = 6426 := ⟨rfl, rfl⟩

/-- Exodus 26:26 (Pym 38, 3191). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 38 ∧ verseTotal .Hebrew v1_328 = 3191 := ⟨rfl, rfl⟩

/-- Exodus 26:27 (Pym 61, 5258). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Vav, .Het, .Mem, .Shin, .He],
    [.Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Lamed, .Qof, .Resh, .Shin, .Yod],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Yod, .Resh, .Kaf, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .He]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 61 ∧ verseTotal .Hebrew v1_329 = 5258 := ⟨rfl, rfl⟩

/-- Exodus 26:28 (Pym 37, 2570). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Resh, .Yod, .Het],
    [.He, .Tav, .Yod, .Kaf, .NunFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Mem, .Bet, .Resh, .Het],
    [.Mem, .NunFinal],
    [.He, .Qof, .Tsadi, .He],
    [.Alef, .Lamed],
    [.He, .Qof, .Tsadi, .He]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 37 ∧ verseTotal .Hebrew v1_330 = 2570 := ⟨rfl, rfl⟩

/-- Exodus 26:29 (Pym 59, 5391). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Qof, .Resh, .Shin, .Yod, .MemFinal],
    [.Tav, .Tsadi, .Pe, .He],
    [.Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Tet, .Bet, .Ayin, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Zayin, .He, .Bet],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Yod, .Het, .MemFinal],
    [.Zayin, .He, .Bet]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 59 ∧ verseTotal .Hebrew v1_331 = 5391 := ⟨rfl, rfl⟩

/-- Exodus 26:30 (Pym 29, 3146). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Mem, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .He, .Resh]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 29 ∧ verseTotal .Hebrew v1_332 = 3146 := ⟨rfl, rfl⟩

/-- Exodus 26:31 (Pym 54, 6849). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Pe, .Resh, .Kaf, .Tav],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav, .He],
    [.Kaf, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 54 ∧ verseTotal .Hebrew v1_333 = 6849 := ⟨rfl, rfl⟩

/-- Exodus 26:32 (Pym 54, 3092). -/
def v1_334 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 54 ∧ verseTotal .Hebrew v1_334 = 3092 := ⟨rfl, rfl⟩

/-- Exodus 26:33 (Pym 84, 8533). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Tav, .Het, .Tav],
    [.He, .Qof, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .He, .Bet, .Dalet, .Yod, .Lamed, .He],
    [.He, .Pe, .Resh, .Kaf, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.He, .Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 84 ∧ verseTotal .Hebrew v1_335 = 8533 := ⟨rfl, rfl⟩

/-- Exodus 26:34 (Pym 31, 3663). -/
def v1_336 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.He, .Kaf, .Pe, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Tav],
    [.Bet, .Qof, .Dalet, .Shin],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 31 ∧ verseTotal .Hebrew v1_336 = 3663 := ⟨rfl, rfl⟩

/-- Exodus 26:35 (Pym 69, 6567). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Resh, .He],
    [.Nun, .Kaf, .Het],
    [.He, .Shin, .Lamed, .Het, .NunFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Vav, .He, .Shin, .Lamed, .Het, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Lamed, .Ayin],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 69 ∧ verseTotal .Hebrew v1_337 = 6567 := ⟨rfl, rfl⟩

/-- Exodus 26:36 (Pym 49, 5795). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Lamed, .Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 49 ∧ verseTotal .Hebrew v1_338 = 5795 := ⟨rfl, rfl⟩

/-- Exodus 26:37 (Pym 61, 4757). -/
def v1_339 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Mem, .Samekh, .KafFinal],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Yod, .Tsadi, .Qof, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 61 ∧ verseTotal .Hebrew v1_339 = 4757 := ⟨rfl, rfl⟩

/-- Exodus 27:1 (Pym 65, 5804). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Resh, .Het, .Bet],
    [.Resh, .Bet, .Vav, .Ayin],
    [.Yod, .He, .Yod, .He],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Shin, .Lamed, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Qof, .Mem, .Tav, .Vav]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 65 ∧ verseTotal .Hebrew v1_340 = 5804 := ⟨rfl, rfl⟩

/-- Exodus 27:2 (Pym 49, 5599). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Tav, .Yod, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Qof, .Resh, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 49 ∧ verseTotal .Hebrew v1_341 = 5599 := ⟨rfl, rfl⟩

/-- Exodus 27:3 (Pym 59, 5784). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Samekh, .Yod, .Resh, .Tav, .Yod, .Vav],
    [.Lamed, .Dalet, .Shin, .Nun, .Vav],
    [.Vav, .Yod, .Ayin, .Yod, .Vav],
    [.Vav, .Mem, .Zayin, .Resh, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Zayin, .Lamed, .Gimel, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Het, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod, .Vav],
    [.Tav, .Ayin, .Shin, .He],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 59 ∧ verseTotal .Hebrew v1_342 = 5784 := ⟨rfl, rfl⟩

/-- Exodus 27:4 (Pym 57, 7445). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Mem, .Kaf, .Bet, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Shin, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Resh, .Shin, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Tet, .Bet, .Ayin, .Tav],
    [.Nun, .Het, .Shin, .Tav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Qof, .Tsadi, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 57 ∧ verseTotal .Hebrew v1_343 = 7445 := ⟨rfl, rfl⟩

/-- Exodus 27:5 (Pym 44, 4078). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Tav, .Het, .Tav],
    [.Kaf, .Resh, .Kaf, .Bet],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Resh, .Shin, .Tav],
    [.Ayin, .Dalet],
    [.Het, .Tsadi, .Yod],
    [.He, .Mem, .Zayin, .Bet, .Het]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 44 ∧ verseTotal .Hebrew v1_344 = 4078 := ⟨rfl, rfl⟩

/-- Exodus 27:6 (Pym 36, 3259). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Dalet, .Yod],
    [.Ayin, .Tsadi, .Yod],
    [.Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Pe, .Yod, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 36 ∧ verseTotal .Hebrew v1_345 = 3259 := ⟨rfl, rfl⟩

/-- Exodus 27:7 (Pym 46, 3586). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Bet, .Alef],
    [.Alef, .Tav],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Bet, .Tet, .Bet, .Ayin, .Tav],
    [.Vav, .He, .Yod, .Vav],
    [.He, .Bet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Tsadi, .Lamed, .Ayin, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Bet, .Shin, .Alef, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 46 ∧ verseTotal .Hebrew v1_346 = 3586 := ⟨rfl, rfl⟩

/-- Exodus 27:8 (Pym 34, 3496). -/
def v1_347 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Vav, .Bet],
    [.Lamed, .Het, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .He],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .He, .Resh],
    [.Kaf, .NunFinal],
    [.Yod, .Ayin, .Shin, .Vav]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 34 ∧ verseTotal .Hebrew v1_347 = 3496 := ⟨rfl, rfl⟩

/-- Exodus 27:9 (Pym 60, 5541). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Resh],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Nun, .Gimel, .Bet],
    [.Tav, .Yod, .Mem, .Nun, .He],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Het, .Tsadi, .Resh],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Alef, .He],
    [.Bet, .Alef, .Mem, .He],
    [.Alef, .Resh, .KafFinal],
    [.Lamed, .Pe, .Alef, .He],
    [.He, .Alef, .Het, .Tav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 60 ∧ verseTotal .Hebrew v1_348 = 5541 := ⟨rfl, rfl⟩

/-- Exodus 27:10 (Pym 46, 3070). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Yod, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 46 ∧ verseTotal .Hebrew v1_349 = 3070 := ⟨rfl, rfl⟩

/-- Exodus 27:11 (Pym 71, 4613). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .KafFinal],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Mem, .Alef, .He],
    [.Alef, .Resh, .KafFinal],
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Vav, .Yod],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Vav, .Het, .Shin, .Qof, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 71 ∧ verseTotal .Hebrew v1_350 = 4613 := ⟨rfl, rfl⟩

/-- Exodus 27:12 (Pym 48, 3209). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Het, .Tsadi, .Resh],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Yod, .MemFinal],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Shin, .Resh, .He]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 48 ∧ verseTotal .Hebrew v1_351 = 3209 := ⟨rfl, rfl⟩

/-- Exodus 27:13 (Pym 29, 1883). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Bet],
    [.He, .Het, .Tsadi, .Resh],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Qof, .Dalet, .Mem, .He],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Alef, .Mem, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 29 ∧ verseTotal .Hebrew v1_352 = 1883 := ⟨rfl, rfl⟩

/-- Exodus 27:14 (Pym 41, 3310). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Mem, .He],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Tav, .PeFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 41 ∧ verseTotal .Hebrew v1_353 = 3310 := ⟨rfl, rfl⟩

/-- Exodus 27:15 (Pym 43, 4029). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Tav, .PeFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Het, .Mem, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Qof, .Lamed, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Shin, .Lamed, .Shin, .He]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 43 ∧ verseTotal .Hebrew v1_354 = 4029 := ⟨rfl, rfl⟩

/-- Exodus 27:16 (Pym 76, 6866). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Mem, .Samekh, .KafFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 76 ∧ verseTotal .Hebrew v1_355 = 6866 := ⟨rfl, rfl⟩

/-- Exodus 27:17 (Pym 43, 2316). -/
def v1_356 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Vav, .Dalet, .Yod],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Het, .Shin, .Qof, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Vav, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 43 ∧ verseTotal .Hebrew v1_356 = 2316 := ⟨rfl, rfl⟩

/-- Exodus 27:18 (Pym 57, 4599). -/
def v1_357 : VerseOf .Hebrew := [
    [.Alef, .Resh, .KafFinal],
    [.He, .Het, .Tsadi, .Resh],
    [.Mem, .Alef, .He],
    [.Bet, .Alef, .Mem, .He],
    [.Vav, .Resh, .Het, .Bet],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Bet, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Vav, .Qof, .Mem, .He],
    [.Het, .Mem, .Shin],
    [.Alef, .Mem, .Vav, .Tav],
    [.Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Vav, .Alef, .Dalet, .Nun, .Yod, .He, .MemFinal],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 57 ∧ verseTotal .Hebrew v1_357 = 4599 := ⟨rfl, rfl⟩

/-- Exodus 27:19 (Pym 43, 3906). -/
def v1_358 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Tav, .Dalet, .Tav, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Tav, .Dalet, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Nun, .Het, .Shin, .Tav]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 43 ∧ verseTotal .Hebrew v1_358 = 3906 := ⟨rfl, rfl⟩

/-- Exodus 27:20 (Pym 55, 5288). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Mem, .NunFinal],
    [.Zayin, .Yod, .Tav],
    [.Zayin, .KafFinal],
    [.Kaf, .Tav, .Yod, .Tav],
    [.Lamed, .Mem, .Alef, .Vav, .Resh],
    [.Lamed, .He, .Ayin, .Lamed, .Tav],
    [.Nun, .Resh],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 55 ∧ verseTotal .Hebrew v1_359 = 5288 := ⟨rfl, rfl⟩

/-- Exodus 27:21 (Pym 82, 6405). -/
def v1_360 : VerseOf .Hebrew := [
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Pe, .Resh, .Kaf, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Dalet, .Tav],
    [.Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Mem, .Ayin, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 82 ∧ verseTotal .Hebrew v1_360 = 6405 := ⟨rfl, rfl⟩

/-- Exodus 28:1 (Pym 83, 5204). -/
def v1_361 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .He, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Yod, .Tav, .Mem, .Resh],
    [.Bet, .Nun, .Yod],
    [.Alef, .He, .Resh, .NunFinal]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 83 ∧ verseTotal .Hebrew v1_361 = 5204 := ⟨rfl, rfl⟩

/-- Exodus 28:2 (Pym 33, 2713). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Bet, .Vav, .Dalet],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 33 ∧ verseTotal .Hebrew v1_362 = 2713 := ⟨rfl, rfl⟩

/-- Exodus 28:3 (Pym 60, 4133). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Het, .Kaf, .Mem, .Yod],
    [.Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef, .Tav, .Yod, .Vav],
    [.Resh, .Vav, .Het],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Kaf, .He, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 60 ∧ verseTotal .Hebrew v1_363 = 4133 := ⟨rfl, rfl⟩

/-- Exodus 28:4 (Pym 82, 5385). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.He, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Het, .Shin, .NunFinal],
    [.Vav, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Mem, .Ayin, .Yod, .Lamed],
    [.Vav, .Kaf, .Tav, .Nun, .Tav],
    [.Tav, .Shin, .Bet, .TsadiFinal],
    [.Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Vav, .Alef, .Bet, .Nun, .Tet],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Kaf, .He, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 82 ∧ verseTotal .Hebrew v1_364 = 5385 := ⟨rfl, rfl⟩

/-- Exodus 28:5 (Pym 48, 5253). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .He, .MemFinal],
    [.Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Shin]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 48 ∧ verseTotal .Hebrew v1_365 = 5253 := ⟨rfl, rfl⟩

/-- Exodus 28:6 (Pym 45, 5181). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 45 ∧ verseTotal .Hebrew v1_366 = 5181 := ⟨rfl, rfl⟩

/-- Exodus 28:7 (Pym 32, 3505). -/
def v1_367 : VerseOf .Hebrew := [
    [.Shin, .Tav, .Yod],
    [.Kaf, .Tav, .Pe, .Tav],
    [.Het, .Bet, .Resh, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Alef, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Bet, .Resh]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 32 ∧ verseTotal .Hebrew v1_367 = 3505 := ⟨rfl, rfl⟩

/-- Exodus 28:8 (Pym 59, 5620). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Het, .Shin, .Bet],
    [.Alef, .Pe, .Dalet, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Kaf, .Mem, .Ayin, .Shin, .He, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 59 ∧ verseTotal .Hebrew v1_368 = 5620 := ⟨rfl, rfl⟩

/-- Exodus 28:9 (Pym 39, 4461). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Alef, .Bet, .Nun, .Yod],
    [.Shin, .He, .MemFinal],
    [.Vav, .Pe, .Tav, .Het, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 39 ∧ verseTotal .Hebrew v1_369 = 4461 := ⟨rfl, rfl⟩

/-- Exodus 28:10 (Pym 54, 6294). -/
def v1_370 : VerseOf .Hebrew := [
    [.Shin, .Shin, .He],
    [.Mem, .Shin, .Mem, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Alef, .Het, .Tav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav],
    [.He, .Shin, .Shin, .He],
    [.He, .Nun, .Vav, .Tav, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .NunFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Kaf, .Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 54 ∧ verseTotal .Hebrew v1_370 = 6294 := ⟨rfl, rfl⟩

/-- Exodus 28:11 (Pym 66, 8048). -/
def v1_371 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Resh, .Shin],
    [.Alef, .Bet, .NunFinal],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Tav, .MemFinal],
    [.Tav, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Samekh, .Bet, .Tav],
    [.Mem, .Shin, .Bet, .Tsadi, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 66 ∧ verseTotal .Hebrew v1_371 = 8048 := ⟨rfl, rfl⟩

/-- Exodus 28:12 (Pym 80, 7657). -/
def v1_372 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .Pe, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Alef, .Bet, .Nun, .Yod],
    [.Zayin, .Kaf, .Resh, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Kaf, .Tav, .Pe, .Yod, .Vav],
    [.Lamed, .Zayin, .Kaf, .Resh, .NunFinal]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 80 ∧ verseTotal .Hebrew v1_372 = 7657 := ⟨rfl, rfl⟩

/-- Exodus 28:13 (Pym 13, 1632). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Shin, .Bet, .Tsadi, .Tav],
    [.Zayin, .He, .Bet]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 13 ∧ verseTotal .Hebrew v1_373 = 1632 := ⟨rfl, rfl⟩

/-- Exodus 28:14 (Pym 60, 9404). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod],
    [.Shin, .Resh, .Shin, .Resh, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Gimel, .Bet, .Lamed, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.Shin, .Resh, .Shin, .Resh, .Tav],
    [.He, .Ayin, .Bet, .Tav, .Tav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Bet, .Tsadi, .Tav]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 60 ∧ verseTotal .Hebrew v1_374 = 9404 := ⟨rfl, rfl⟩

/-- Exodus 28:15 (Pym 68, 8415). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Het, .Shin, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Ayin, .Shin, .He],
    [.Het, .Shin, .Bet],
    [.Kaf, .Mem, .Ayin, .Shin, .He],
    [.Alef, .Pe, .Dalet],
    [.Tav, .Ayin, .Shin, .Nun, .Vav],
    [.Zayin, .He, .Bet],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Vav, .Shin, .Shin],
    [.Mem, .Shin, .Zayin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 68 ∧ verseTotal .Hebrew v1_375 = 8415 := ⟨rfl, rfl⟩

/-- Exodus 28:16 (Pym 27, 2107). -/
def v1_376 : VerseOf .Hebrew := [
    [.Resh, .Bet, .Vav, .Ayin],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Pe, .Vav, .Lamed],
    [.Zayin, .Resh, .Tav],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Vav, .Zayin, .Resh, .Tav],
    [.Resh, .Het, .Bet, .Vav]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 27 ∧ verseTotal .Hebrew v1_376 = 2107 := ⟨rfl, rfl⟩

/-- Exodus 28:17 (Pym 50, 2909). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Tav],
    [.Bet, .Vav],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Tet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Bet, .NunFinal],
    [.Tet, .Vav, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Pe, .Tet, .Dalet, .He],
    [.Vav, .Bet, .Resh, .Qof, .Tav],
    [.He, .Tet, .Vav, .Resh],
    [.He, .Alef, .Het, .Dalet]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 50 ∧ verseTotal .Hebrew v1_377 = 2909 := ⟨rfl, rfl⟩

/-- Exodus 28:18 (Pym 21, 1182). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Shin, .Nun, .Yod],
    [.Nun, .Pe, .KafFinal],
    [.Samekh, .Pe, .Yod, .Resh],
    [.Vav, .Yod, .He, .Lamed, .MemFinal]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 21 ∧ verseTotal .Hebrew v1_378 = 1182 := ⟨rfl, rfl⟩

/-- Exodus 28:19 (Pym 23, 1649). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Lamed, .Shin, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Vav, .Alef, .Het, .Lamed, .Mem, .He]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 23 ∧ verseTotal .Hebrew v1_379 = 1649 := ⟨rfl, rfl⟩

/-- Exodus 28:20 (Pym 45, 3531). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .He, .Tet, .Vav, .Resh],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Resh, .Shin, .Yod, .Shin],
    [.Vav, .Shin, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .He],
    [.Mem, .Shin, .Bet, .Tsadi, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Mem, .Lamed, .Vav, .Alef, .Tav, .MemFinal]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 45 ∧ verseTotal .Hebrew v1_380 = 3531 := ⟨rfl, rfl⟩

/-- Exodus 28:21 (Pym 71, 7698). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Vav, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Vav],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Shin, .Bet, .Tet]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 71 ∧ verseTotal .Hebrew v1_381 = 7698 := ⟨rfl, rfl⟩

/-- Exodus 28:22 (Pym 33, 4005). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Het, .Shin, .NunFinal],
    [.Shin, .Resh, .Shin, .Tav],
    [.Gimel, .Bet, .Lamed, .Tav],
    [.Mem, .Ayin, .Shin, .He],
    [.Ayin, .Bet, .Tav],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 33 ∧ verseTotal .Hebrew v1_382 = 4005 := ⟨rfl, rfl⟩

/-- Exodus 28:23 (Pym 50, 6338). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.He, .Het, .Shin, .NunFinal],
    [.Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 50 ∧ verseTotal .Hebrew v1_383 = 6338 := ⟨rfl, rfl⟩

/-- Exodus 28:24 (Pym 38, 5149). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Ayin, .Bet, .Tav, .Tav],
    [.He, .Zayin, .He, .Bet],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Tet, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 38 ∧ verseTotal .Hebrew v1_384 = 5149 := ⟨rfl, rfl⟩

/-- Exodus 28:25 (Pym 58, 8013). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.Shin, .Tav, .Yod],
    [.He, .Ayin, .Bet, .Tav, .Tav],
    [.Tav, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Shin, .Bet, .Tsadi, .Vav, .Tav],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Tav, .Pe, .Vav, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod, .Vav]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 58 ∧ verseTotal .Hebrew v1_385 = 8013 := ⟨rfl, rfl⟩

/-- Exodus 28:26 (Pym 58, 6800). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod],
    [.Qof, .Tsadi, .Vav, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.He, .Alef, .Pe, .Dalet],
    [.Bet, .Yod, .Tav, .He]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 58 ∧ verseTotal .Hebrew v1_386 = 6800 := ⟨rfl, rfl⟩

/-- Exodus 28:27 (Pym 75, 7309). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Shin, .Tav, .Yod],
    [.Tet, .Bet, .Ayin, .Vav, .Tav],
    [.Zayin, .He, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.Kaf, .Tav, .Pe, .Vav, .Tav],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Mem, .Lamed, .Mem, .Tet, .He],
    [.Mem, .Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Ayin, .Mem, .Tav],
    [.Mem, .Het, .Bet, .Resh, .Tav, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Vav, .Dalet]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 75 ∧ verseTotal .Hebrew v1_387 = 7309 := ⟨rfl, rfl⟩

/-- Exodus 28:28 (Pym 70, 5185). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav],
    [.He, .Het, .Shin, .NunFinal],
    [.Mem, .Tet, .Bet, .Ayin, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tet, .Bet, .Ayin, .Tav],
    [.He, .Alef, .Pe, .Dalet],
    [.Bet, .Pe, .Tav, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Het, .Shin, .Bet],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Het],
    [.He, .Het, .Shin, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Pe, .Vav, .Dalet]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 70 ∧ verseTotal .Hebrew v1_388 = 5185 := ⟨rfl, rfl⟩

/-- Exodus 28:29 (Pym 63, 4703). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Shin, .NunFinal],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Bet, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Zayin, .Kaf, .Resh, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 63 ∧ verseTotal .Hebrew v1_389 = 4703 := ⟨rfl, rfl⟩

/-- Exodus 28:30 (Pym 93, 6700). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav],
    [.Alef, .Lamed],
    [.Het, .Shin, .NunFinal],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Tav],
    [.He, .Alef, .Vav, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Lamed, .Bet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Bet, .Alef, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Mem, .Yod, .Dalet]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 93 ∧ verseTotal .Hebrew v1_390 = 6700 := ⟨rfl, rfl⟩

/-- Exodus 28:31 (Pym 24, 2373). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Yod, .Lamed],
    [.He, .Alef, .Pe, .Vav, .Dalet],
    [.Kaf, .Lamed, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 24 ∧ verseTotal .Hebrew v1_391 = 2373 := ⟨rfl, rfl⟩

/-- Exodus 28:32 (Pym 56, 3487). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Pe, .Yod],
    [.Resh, .Alef, .Shin, .Vav],
    [.Bet, .Tav, .Vav, .Kaf, .Vav],
    [.Shin, .Pe, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Pe, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Ayin, .Shin, .He],
    [.Alef, .Resh, .Gimel],
    [.Kaf, .Pe, .Yod],
    [.Tav, .Het, .Resh, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Ayin]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 56 ∧ verseTotal .Hebrew v1_392 = 3487 := ⟨rfl, rfl⟩

/-- Exodus 28:33 (Pym 64, 5298). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod, .Vav],
    [.Resh, .Mem, .Nun, .Yod],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .Alef, .Resh, .Gimel, .Mem, .NunFinal],
    [.Vav, .Tav, .Vav, .Lamed, .Ayin, .Tav],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod, .Vav],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Pe, .Ayin, .Mem, .Nun, .Yod],
    [.Zayin, .He, .Bet],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 64 ∧ verseTotal .Hebrew v1_393 = 5298 := ⟨rfl, rfl⟩

/-- Exodus 28:34 (Pym 39, 1787). -/
def v1_394 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Mem, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Resh, .Mem, .Vav, .NunFinal],
    [.Pe, .Ayin, .Mem, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Vav, .Resh, .Mem, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Shin, .Vav, .Lamed, .Yod],
    [.He, .Mem, .Ayin, .Yod, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 39 ∧ verseTotal .Hebrew v1_394 = 1787 := ⟨rfl, rfl⟩

/-- Exodus 28:35 (Pym 54, 3565). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Vav, .Nun, .Shin, .Mem, .Ayin],
    [.Qof, .Vav, .Lamed, .Vav],
    [.Bet, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Qof, .Dalet, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Tsadi, .Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 54 ∧ verseTotal .Hebrew v1_395 = 3565 := ⟨rfl, rfl⟩

/-- Exodus 28:36 (Pym 40, 3632). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Zayin, .He, .Bet],
    [.Tet, .He, .Vav, .Resh],
    [.Vav, .Pe, .Tav, .Het, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Pe, .Tav, .Vav, .Het, .Yod],
    [.Het, .Tav, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 40 ∧ verseTotal .Hebrew v1_396 = 3632 := ⟨rfl, rfl⟩

/-- Exodus 28:37 (Pym 47, 4356). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Tav, .Yod, .Lamed],
    [.Tav, .Kaf, .Lamed, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 47 ∧ verseTotal .Hebrew v1_397 = 4356 := ⟨rfl, rfl⟩

/-- Exodus 28:38 (Pym 92, 6453). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Het],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Nun, .Shin, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Ayin, .Vav, .NunFinal],
    [.He, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Dalet, .Yod, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Tav, .Nun, .Tav],
    [.Qof, .Dalet, .Shin, .Yod, .He, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Het, .Vav],
    [.Tav, .Mem, .Yod, .Dalet],
    [.Lamed, .Resh, .Tsadi, .Vav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 92 ∧ verseTotal .Hebrew v1_398 = 6453 := ⟨rfl, rfl⟩

/-- Exodus 28:39 (Pym 40, 5917). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tsadi, .Tav],
    [.He, .Kaf, .Tav, .Nun, .Tav],
    [.Shin, .Shin],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Tsadi, .Nun, .Pe, .Tav],
    [.Shin, .Shin],
    [.Vav, .Alef, .Bet, .Nun, .Tet],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Resh, .Qof, .MemFinal]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 40 ∧ verseTotal .Hebrew v1_399 = 5917 := ⟨rfl, rfl⟩
