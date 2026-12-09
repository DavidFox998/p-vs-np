/-!
# The Tapestry — Tanakh 02-Exod, part 1 of 4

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


/-- Exodus 1:1 (Pym 44, 3161). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Yod, .Shin],
    [.Vav, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Alef, .Vav]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 44 ∧ verseTotal .Hebrew v0_0 = 3161 := ⟨rfl, rfl⟩

/-- Exodus 1:2 (Pym 19, 807). -/
def v0_1 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 19 ∧ verseTotal .Hebrew v0_1 = 807 := ⟨rfl, rfl⟩

/-- Exodus 1:3 (Pym 16, 1083). -/
def v0_2 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 16 ∧ verseTotal .Hebrew v0_2 = 1083 := ⟨rfl, rfl⟩

/-- Exodus 1:4 (Pym 14, 1144). -/
def v0_3 : VerseOf .Hebrew := [
    [.Dalet, .NunFinal],
    [.Vav, .Nun, .Pe, .Tav, .Lamed, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Shin, .Resh]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 14 ∧ verseTotal .Hebrew v0_3 = 1144 := ⟨rfl, rfl⟩

/-- Exodus 1:5 (Pym 42, 2450). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Yod, .Tsadi, .Alef, .Yod],
    [.Yod, .Resh, .KafFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.He, .Yod, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 42 ∧ verseTotal .Hebrew v0_4 = 2450 := ⟨rfl, rfl⟩

/-- Exodus 1:6 (Pym 26, 981). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Dalet, .Vav, .Resh],
    [.He, .He, .Vav, .Alef]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 26 ∧ verseTotal .Hebrew v0_5 = 981 := ⟨rfl, rfl⟩

/-- Exodus 1:7 (Pym 48, 3259). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Pe, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Resh, .Tsadi, .Vav],
    [.Vav, .Yod, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Ayin, .Tsadi, .Mem, .Vav],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 48 ∧ verseTotal .Hebrew v0_6 = 3259 := ⟨rfl, rfl⟩

/-- Exodus 1:8 (Pym 31, 2211). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Dalet, .Shin],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 31 ∧ verseTotal .Hebrew v0_7 = 2211 := ⟨rfl, rfl⟩

/-- Exodus 1:9 (Pym 34, 1727). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.He, .Nun, .He],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Bet],
    [.Vav, .Ayin, .Tsadi, .Vav, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 34 ∧ verseTotal .Hebrew v0_8 = 1727 := ⟨rfl, rfl⟩

/-- Exodus 1:10 (Pym 70, 3316). -/
def v0_9 : VerseOf .Hebrew := [
    [.He, .Bet, .He],
    [.Nun, .Tav, .Het, .Kaf, .Mem, .He],
    [.Lamed, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Resh, .Bet, .He],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Vav, .Samekh, .PeFinal],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Alef, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Lamed, .Het, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.Vav, .Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 70 ∧ verseTotal .Hebrew v0_9 = 3316 := ⟨rfl, rfl⟩

/-- Exodus 1:11 (Pym 62, 5465). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Shin, .Resh, .Yod],
    [.Mem, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Ayin, .Nun, .Tav, .Vav],
    [.Bet, .Samekh, .Bet, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Samekh, .Kaf, .Nun, .Vav, .Tav],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Pe, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Mem, .Samekh, .Samekh]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 62 ∧ verseTotal .Hebrew v0_10 = 5465 := ⟨rfl, rfl⟩

/-- Exodus 1:12 (Pym 42, 2808). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .NunFinal],
    [.Yod, .Resh, .Bet, .He],
    [.Vav, .Kaf, .NunFinal],
    [.Yod, .Pe, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Qof, .Tsadi, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 42 ∧ verseTotal .Hebrew v0_11 = 2808 := ⟨rfl, rfl⟩

/-- Exodus 1:13 (Pym 25, 1784). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Pe, .Resh, .KafFinal]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 25 ∧ verseTotal .Hebrew v0_12 = 1784 := ⟨rfl, rfl⟩

/-- Exodus 1:14 (Pym 67, 4163). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Resh, .Resh, .Vav],
    [.Alef, .Tav],
    [.Het, .Yod, .Yod, .He, .MemFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .He],
    [.Qof, .Shin, .He],
    [.Bet, .Het, .Mem, .Resh],
    [.Vav, .Bet, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .He],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Bet, .He, .MemFinal],
    [.Bet, .Pe, .Resh, .KafFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 67 ∧ verseTotal .Hebrew v0_13 = 4163 := ⟨rfl, rfl⟩

/-- Exodus 1:15 (Pym 50, 5040). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.He, .Alef, .Het, .Tav],
    [.Shin, .Pe, .Resh, .He],
    [.Vav, .Shin, .MemFinal],
    [.He, .Shin, .Nun, .Yod, .Tav],
    [.Pe, .Vav, .Ayin, .He]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 50 ∧ verseTotal .Hebrew v0_14 = 5040 := ⟨rfl, rfl⟩

/-- Exodus 1:16 (Pym 61, 3849). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Lamed, .Dalet, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Mem, .Tav, .NunFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Tav],
    [.He, .Yod, .Alef],
    [.Vav, .Het, .Yod, .He]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 61 ∧ verseTotal .Hebrew v0_15 = 3849 := ⟨rfl, rfl⟩

/-- Exodus 1:17 (Pym 60, 4338). -/
def v0_16 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Yod, .Resh, .Alef, .NunFinal],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Het, .Yod, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 60 ∧ verseTotal .Hebrew v0_16 = 4338 := ⟨rfl, rfl⟩

/-- Exodus 1:18 (Pym 57, 3805). -/
def v0_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .NunFinal],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Ayin, .Shin, .Yod, .Tav, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Tav, .Het, .Yod, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 57 ∧ verseTotal .Hebrew v0_17 = 3805 := ⟨rfl, rfl⟩

/-- Exodus 1:19 (Pym 71, 5290). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .NunFinal],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .Tav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Het, .Yod, .Vav, .Tav],
    [.He, .Nun, .He],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .He, .NunFinal],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 71 ∧ verseTotal .Hebrew v0_18 = 5290 := ⟨rfl, rfl⟩

/-- Exodus 1:20 (Pym 32, 1237). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Vav, .Yod, .Resh, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Tsadi, .Mem, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 32 ∧ verseTotal .Hebrew v0_19 = 1237 := ⟨rfl, rfl⟩

/-- Exodus 1:21 (Pym 35, 2172). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Vav],
    [.He, .Mem, .Yod, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Tav, .Yod, .MemFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 35 ∧ verseTotal .Hebrew v0_20 = 2172 := ⟨rfl, rfl⟩

/-- Exodus 1:22 (Pym 51, 3025). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Bet, .NunFinal],
    [.He, .Yod, .Lamed, .Vav, .Dalet],
    [.He, .Yod, .Alef, .Resh, .He],
    [.Tav, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Tav],
    [.Tav, .Het, .Yod, .Vav, .NunFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 51 ∧ verseTotal .Hebrew v0_21 = 3025 := ⟨rfl, rfl⟩

/-- Exodus 2:1 (Pym 25, 1848). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Bet, .Yod, .Tav],
    [.Lamed, .Vav, .Yod],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Lamed, .Vav, .Yod]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 25 ∧ verseTotal .Hebrew v0_22 = 1848 := ⟨rfl, rfl⟩

/-- Exodus 2:2 (Pym 45, 4027). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Tsadi, .Pe, .Nun, .He, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Yod, .Resh, .Het, .Yod, .MemFinal]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 45 ∧ verseTotal .Hebrew v0_23 = 4027 := ⟨rfl, rfl⟩

/-- Exodus 2:3 (Pym 72, 6416). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .He],
    [.Ayin, .Vav, .Dalet],
    [.He, .Tsadi, .Pe, .Yod, .Nun, .Vav],
    [.Vav, .Tav, .Qof, .Het],
    [.Lamed, .Vav],
    [.Tav, .Bet, .Tav],
    [.Gimel, .Mem, .Alef],
    [.Vav, .Tav, .Het, .Mem, .Resh, .He],
    [.Bet, .Het, .Mem, .Resh],
    [.Vav, .Bet, .Zayin, .Pe, .Tav],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Bet, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Bet, .Samekh, .Vav, .PeFinal],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 72 ∧ verseTotal .Hebrew v0_24 = 6416 := ⟨rfl, rfl⟩

/-- Exodus 2:4 (Pym 25, 2236). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .Tsadi, .Bet],
    [.Alef, .Het, .Tav, .Vav],
    [.Mem, .Resh, .Het, .Qof],
    [.Lamed, .Dalet, .Ayin, .He],
    [.Mem, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Vav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 25 ∧ verseTotal .Hebrew v0_25 = 2236 := ⟨rfl, rfl⟩

/-- Exodus 2:5 (Pym 73, 7646). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Dalet],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Resh, .Het, .TsadiFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Nun, .Ayin, .Resh, .Tav, .Yod, .He],
    [.He, .Lamed, .Kaf, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Tav, .Bet, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Samekh, .Vav, .PeFinal],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Alef, .Mem, .Tav, .He],
    [.Vav, .Tav, .Qof, .Het, .He]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 73 ∧ verseTotal .Hebrew v0_26 = 7646 := ⟨rfl, rfl⟩

/-- Exodus 2:6 (Pym 54, 4055). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Tav, .Het],
    [.Vav, .Tav, .Resh, .Alef, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .He, .Nun, .He],
    [.Nun, .Ayin, .Resh],
    [.Bet, .Kaf, .He],
    [.Vav, .Tav, .Het, .Mem, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod, .Lamed, .Dalet, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Zayin, .He]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 54 ∧ verseTotal .Hebrew v0_27 = 4055 := ⟨rfl, rfl⟩

/-- Exodus 2:7 (Pym 58, 5422). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Alef, .Lamed, .KafFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .He],
    [.Mem, .Yod, .Nun, .Qof, .Tav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Tav, .Yod, .Nun, .Qof],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 58 ∧ verseTotal .Hebrew v0_28 = 5422 := ⟨rfl, rfl⟩

/-- Exodus 2:8 (Pym 38, 3303). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Kaf, .Yod],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.He, .Ayin, .Lamed, .Mem, .He],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Alef, .MemFinal],
    [.He, .Yod, .Lamed, .Dalet]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 38 ∧ verseTotal .Hebrew v0_29 = 3303 := ⟨rfl, rfl⟩

/-- Exodus 2:9 (Pym 69, 5123). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Yod, .Lamed, .Yod, .Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.He, .Zayin, .He],
    [.Vav, .He, .Yod, .Nun, .Qof, .He, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Shin, .Kaf, .Resh, .KafFinal],
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Alef, .Shin, .He],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Nun, .Yod, .Qof, .He, .Vav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 69 ∧ verseTotal .Hebrew v0_30 = 5123 := ⟨rfl, rfl⟩

/-- Exodus 2:10 (Pym 61, 4478). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Bet, .Alef, .He, .Vav],
    [.Lamed, .Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Mem, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .Shin, .Yod, .Tav, .He, .Vav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 61 ∧ verseTotal .Hebrew v0_31 = 4478 := ⟨rfl, rfl⟩

/-- Exodus 2:11 (Pym 66, 3086). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Bet, .Samekh, .Bet, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Mem, .Kaf, .He],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Bet, .Resh, .Yod],
    [.Mem, .Alef, .Het, .Yod, .Vav]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 66 ∧ verseTotal .Hebrew v0_32 = 3086 := ⟨rfl, rfl⟩

/-- Exodus 2:12 (Pym 42, 1775). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Kaf, .He],
    [.Vav, .Kaf, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Yod, .Tet, .Mem, .Nun, .He, .Vav],
    [.Bet, .Het, .Vav, .Lamed]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 42 ∧ verseTotal .Hebrew v0_33 = 1775 := ⟨rfl, rfl⟩

/-- Exodus 2:13 (Pym 51, 3516). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Resh, .Shin, .Ayin],
    [.Lamed, .Mem, .He],
    [.Tav, .Kaf, .He],
    [.Resh, .Ayin, .KafFinal]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 51 ∧ verseTotal .Hebrew v0_34 = 3516 := ⟨rfl, rfl⟩

/-- Exodus 2:14 (Pym 77, 6135). -/
def v0_35 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Shin, .Mem, .KafFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Resh],
    [.Vav, .Shin, .Pe, .Tet],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Lamed, .He, .Resh, .Gimel, .Nun, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Mem, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Resh, .Yod],
    [.Vav, .Yod, .Yod, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .NunFinal],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 77 ∧ verseTotal .Hebrew v0_35 = 6135 := ⟨rfl, rfl⟩

/-- Exodus 2:15 (Pym 70, 5259). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Mem, .Shin, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.He, .Bet, .Alef, .Resh]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 70 ∧ verseTotal .Hebrew v0_36 = 5259 := ⟨rfl, rfl⟩

/-- Exodus 2:16 (Pym 57, 4256). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Shin, .Bet, .Ayin],
    [.Bet, .Nun, .Vav, .Tav],
    [.Vav, .Tav, .Bet, .Alef, .Nun, .He],
    [.Vav, .Tav, .Dalet, .Lamed, .Nun, .He],
    [.Vav, .Tav, .Mem, .Lamed, .Alef, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Resh, .He, .Tet, .Yod, .MemFinal],
    [.Lamed, .He, .Shin, .Qof, .Vav, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Alef, .Bet, .Yod, .He, .NunFinal]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 57 ∧ verseTotal .Hebrew v0_37 = 4256 := ⟨rfl, rfl⟩

/-- Exodus 2:17 (Pym 40, 2856). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Resh, .Shin, .Vav, .MemFinal],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Vav, .Shin, .Ayin, .NunFinal],
    [.Vav, .Yod, .Shin, .Qof],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .MemFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 40 ∧ verseTotal .Hebrew v0_38 = 2856 := ⟨rfl, rfl⟩

/-- Exodus 2:18 (Pym 38, 2006). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef, .Nun, .He],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod, .He, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Mem, .He, .Resh, .Tav, .NunFinal],
    [.Bet, .Alef],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 38 ∧ verseTotal .Hebrew v0_39 = 2006 := ⟨rfl, rfl⟩

/-- Exodus 2:19 (Pym 49, 3094). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh, .NunFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.He, .Tsadi, .Yod, .Lamed, .Nun, .Vav],
    [.Mem, .Yod, .Dalet],
    [.He, .Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Dalet, .Lamed, .He],
    [.Dalet, .Lamed, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Qof],
    [.Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 49 ∧ verseTotal .Hebrew v0_40 = 3094 := ⟨rfl, rfl⟩

/-- Exodus 2:20 (Pym 46, 2644). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .Vav],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Ayin, .Zayin, .Bet, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Qof, .Resh, .Alef, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 46 ∧ verseTotal .Hebrew v0_41 = 2644 := ⟨rfl, rfl⟩

/-- Exodus 2:21 (Pym 35, 3872). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Resh, .He],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Mem, .Shin, .He]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 35 ∧ verseTotal .Hebrew v0_42 = 3872 := ⟨rfl, rfl⟩

/-- Exodus 2:22 (Pym 41, 3586). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Bet, .NunFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Gimel, .Resh, .Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Gimel, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Kaf, .Resh, .Yod, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 41 ∧ verseTotal .Hebrew v0_43 = 3586 := ⟨rfl, rfl⟩

/-- Exodus 2:23 (Pym 80, 4045). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Nun, .Het, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.Shin, .Vav, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Bet, .Dalet, .He]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 80 ∧ verseTotal .Hebrew v0_44 = 4045 := ⟨rfl, rfl⟩

/-- Exodus 2:24 (Pym 54, 4699). -/
def v0_45 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Alef, .Qof, .Tav, .MemFinal],
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 54 ∧ verseTotal .Hebrew v0_45 = 4699 := ⟨rfl, rfl⟩

/-- Exodus 2:25 (Pym 28, 1483). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Dalet, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 28 ∧ verseTotal .Hebrew v0_46 = 1483 := ⟨rfl, rfl⟩

/-- Exodus 3:1 (Pym 67, 4089). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.He, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .NunFinal],
    [.Yod, .Tav, .Resh, .Vav],
    [.Het, .Tav, .Nun, .Vav],
    [.Kaf, .He, .NunFinal],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Yod, .Nun, .He, .Gimel],
    [.Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Alef, .Het, .Resh],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Het, .Resh, .Bet, .He]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 67 ∧ verseTotal .Hebrew v0_47 = 4089 := ⟨rfl, rfl⟩

/-- Exodus 3:2 (Pym 61, 2974). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Lamed, .Bet, .Tav],
    [.Alef, .Shin],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Samekh, .Nun, .He],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.He, .Samekh, .Nun, .He],
    [.Bet, .Ayin, .Resh],
    [.Bet, .Alef, .Shin],
    [.Vav, .He, .Samekh, .Nun, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 61 ∧ verseTotal .Hebrew v0_48 = 2974 := ⟨rfl, rfl⟩

/-- Exodus 3:3 (Pym 47, 2396). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Samekh, .Resh, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Alef, .He],
    [.He, .Gimel, .Dalet, .Lamed],
    [.He, .Zayin, .He],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Ayin, .Resh],
    [.He, .Samekh, .Nun, .He]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 47 ∧ verseTotal .Hebrew v0_49 = 2396 := ⟨rfl, rfl⟩

/-- Exodus 3:4 (Pym 59, 3525). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Samekh, .Resh],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Samekh, .Nun, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 59 ∧ verseTotal .Hebrew v0_50 = 3525 := ⟨rfl, rfl⟩

/-- Exodus 3:5 (Pym 60, 4203). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Resh, .Bet],
    [.He, .Lamed, .MemFinal],
    [.Shin, .Lamed],
    [.Nun, .Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Vav, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Dalet, .Mem, .Tav],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 60 ∧ verseTotal .Hebrew v0_51 = 4203 := ⟨rfl, rfl⟩

/-- Exodus 3:6 (Pym 73, 2795). -/
def v0_52 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Mem, .Shin, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Mem, .He, .Bet, .Yod, .Tet],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 73 ∧ verseTotal .Hebrew v0_52 = 2795 := ⟨rfl, rfl⟩

/-- Exodus 3:7 (Pym 71, 6124). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Alef, .He],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Ayin, .Qof, .Tav, .MemFinal],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Nun, .Gimel, .Shin, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Alef, .Bet, .Yod, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 71 ∧ verseTotal .Hebrew v0_53 = 6124 := ⟨rfl, rfl⟩

/-- Exodus 3:8 (Pym 105, 4969). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Dalet],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .Vav],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Ayin, .Lamed, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Tet, .Vav, .Bet, .He],
    [.Vav, .Resh, .Het, .Bet, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Alef, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 105 ∧ verseTotal .Hebrew v0_54 = 4969 := ⟨rfl, rfl⟩

/-- Exodus 3:9 (Pym 55, 4557). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Lamed, .Het, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 55 ∧ verseTotal .Hebrew v0_55 = 4557 := ⟨rfl, rfl⟩

/-- Exodus 3:10 (Pym 43, 2939). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .He],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .KafFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .He, .Vav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 43 ∧ verseTotal .Hebrew v0_56 = 2939 := ⟨rfl, rfl⟩

/-- Exodus 3:11 (Pym 57, 2890). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Kaf, .Yod],
    [.Alef, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 57 ∧ verseTotal .Hebrew v0_57 = 2890 := ⟨rfl, rfl⟩

/-- Exodus 3:12 (Pym 75, 4218). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Zayin, .He],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Tav, .Yod, .KafFinal],
    [.Bet, .He, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Ayin, .Bet, .Dalet, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .He, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 75 ∧ verseTotal .Hebrew v0_58 = 4218 := ⟨rfl, rfl⟩

/-- Exodus 3:13 (Pym 86, 4304). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Shin, .Mem, .Vav],
    [.Mem, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 86 ∧ verseTotal .Hebrew v0_59 = 4304 := ⟨rfl, rfl⟩

/-- Exodus 3:14 (Pym 60, 3338). -/
def v0_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .He, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .He, .Yod, .He],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 60 ∧ verseTotal .Hebrew v0_60 = 3338 := ⟨rfl, rfl⟩

/-- Exodus 3:15 (Pym 105, 5150). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Zayin, .He],
    [.Shin, .Mem, .Yod],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Vav, .Zayin, .He],
    [.Zayin, .Kaf, .Resh, .Yod],
    [.Lamed, .Dalet, .Resh],
    [.Dalet, .Resh]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 105 ∧ verseTotal .Hebrew v0_61 = 5150 := ⟨rfl, rfl⟩

/-- Exodus 3:16 (Pym 99, 6741). -/
def v0_62 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Samekh, .Pe, .Tav],
    [.Alef, .Tav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Shin, .Vav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 99 ∧ verseTotal .Hebrew v0_62 = 6741 := ⟨rfl, rfl⟩

/-- Exodus 3:17 (Pym 76, 4107). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 76 ∧ verseTotal .Hebrew v0_63 = 4107 := ⟨rfl, rfl⟩

/-- Exodus 3:18 (Pym 113, 6771). -/
def v0_64 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Qof, .Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .Yod, .MemFinal],
    [.Nun, .Qof, .Resh, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Nun, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Nun, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 113 ∧ verseTotal .Hebrew v0_64 = 6771 := ⟨rfl, rfl⟩

/-- Exodus 3:19 (Pym 42, 2271). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 42 ∧ verseTotal .Hebrew v0_65 = 2271 := ⟨rfl, rfl⟩

/-- Exodus 3:20 (Pym 60, 5325). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Ayin, .Shin, .He],
    [.Bet, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 60 ∧ verseTotal .Hebrew v0_66 = 5325 := ⟨rfl, rfl⟩

/-- Exodus 3:21 (Pym 46, 3378). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Lamed, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 46 ∧ verseTotal .Hebrew v0_67 = 3378 := ⟨rfl, rfl⟩

/-- Exodus 3:22 (Pym 75, 6638). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Alef, .Lamed, .He],
    [.Alef, .Shin, .He],
    [.Mem, .Shin, .Kaf, .Nun, .Tav, .He],
    [.Vav, .Mem, .Gimel, .Resh, .Tav],
    [.Bet, .Yod, .Tav, .He],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Mem, .Lamed, .Tav],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Nun, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tsadi, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 75 ∧ verseTotal .Hebrew v0_68 = 6638 := ⟨rfl, rfl⟩

/-- Exodus 4:1 (Pym 58, 2253). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Vav, .He, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 58 ∧ verseTotal .Hebrew v0_69 = 2253 := ⟨rfl, rfl⟩

/-- Exodus 4:2 (Pym 28, 729). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Zayin, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Tet, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 28 ∧ verseTotal .Hebrew v0_70 = 729 := ⟨rfl, rfl⟩

/-- Exodus 4:3 (Pym 48, 2688). -/
def v0_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .He, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Nun, .Het, .Shin],
    [.Vav, .Yod, .Nun, .Samekh],
    [.Mem, .Shin, .He],
    [.Mem, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 48 ∧ verseTotal .Hebrew v0_71 = 2688 := ⟨rfl, rfl⟩

/-- Exodus 4:4 (Pym 56, 1856). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Alef, .Het, .Zayin],
    [.Bet, .Zayin, .Nun, .Bet, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Bet, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Kaf, .Pe, .Vav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 56 ∧ verseTotal .Hebrew v0_72 = 1856 := ⟨rfl, rfl⟩

/-- Exodus 4:5 (Pym 58, 1951). -/
def v0_73 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Resh, .Alef, .He],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 58 ∧ verseTotal .Hebrew v0_73 = 1951 := ⟨rfl, rfl⟩

/-- Exodus 4:6 (Pym 61, 2154). -/
def v0_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.He, .Bet, .Alef],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Het, .Yod, .Qof, .KafFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Het, .Yod, .Qof, .Vav],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .He],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Dalet, .Vav],
    [.Mem, .Tsadi, .Resh, .Ayin, .Tav],
    [.Kaf, .Shin, .Lamed, .Gimel]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 61 ∧ verseTotal .Hebrew v0_74 = 2154 := ⟨rfl, rfl⟩

/-- Exodus 4:7 (Pym 53, 2443). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Shin, .Bet],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof, .Vav],
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .He],
    [.Mem, .Het, .Yod, .Qof, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Bet, .He],
    [.Kaf, .Bet, .Shin, .Resh, .Vav]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 53 ∧ verseTotal .Hebrew v0_75 = 2443 := ⟨rfl, rfl⟩

/-- Exodus 4:8 (Pym 55, 2810). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Lamed, .Qof, .Lamed],
    [.He, .Alef, .Tav],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .He, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Lamed, .Qof, .Lamed],
    [.He, .Alef, .Tav],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 55 ∧ verseTotal .Hebrew v0_76 = 2810 := ⟨rfl, rfl⟩

/-- Exodus 4:9 (Pym 98, 6474). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.He, .Alef, .Tav, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Lamed, .Qof, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Shin, .Pe, .Kaf, .Tav],
    [.He, .Yod, .Bet, .Shin, .He],
    [.Vav, .He, .Yod, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Het],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Dalet, .MemFinal],
    [.Bet, .Yod, .Bet, .Shin, .Tav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 98 ∧ verseTotal .Hebrew v0_77 = 6474 := ⟨rfl, rfl⟩

/-- Exodus 4:10 (Pym 82, 3811). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.Mem, .Shin, .Lamed, .Shin, .MemFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Alef, .Zayin],
    [.Dalet, .Bet, .Resh, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet],
    [.Pe, .He],
    [.Vav, .Kaf, .Bet, .Dalet],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 82 ∧ verseTotal .Hebrew v0_78 = 3811 := ⟨rfl, rfl⟩

/-- Exodus 4:11 (Pym 60, 2500). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Yod],
    [.Shin, .MemFinal],
    [.Pe, .He],
    [.Lamed, .Alef, .Dalet, .MemFinal],
    [.Alef, .Vav],
    [.Mem, .Yod],
    [.Yod, .Shin, .Vav, .MemFinal],
    [.Alef, .Lamed, .MemFinal],
    [.Alef, .Vav],
    [.Het, .Resh, .Shin],
    [.Alef, .Vav],
    [.Pe, .Qof, .Het],
    [.Alef, .Vav],
    [.Ayin, .Vav, .Resh],
    [.He, .Lamed, .Alef],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 60 ∧ verseTotal .Hebrew v0_79 = 2500 := ⟨rfl, rfl⟩

/-- Exodus 4:12 (Pym 35, 2623). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .He, .Vav, .Resh, .Yod, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Bet, .Resh]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 35 ∧ verseTotal .Hebrew v0_80 = 2623 := ⟨rfl, rfl⟩

/-- Exodus 4:13 (Pym 23, 1477). -/
def v0_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Nun, .Alef],
    [.Bet, .Yod, .Dalet],
    [.Tav, .Shin, .Lamed, .Het]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 23 ∧ verseTotal .Hebrew v0_81 = 1477 := ⟨rfl, rfl⟩

/-- Exodus 4:14 (Pym 81, 3869). -/
def v0_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Lamed, .Vav, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .KafFinal],
    [.Vav, .Resh, .Alef, .KafFinal],
    [.Vav, .Shin, .Mem, .Het],
    [.Bet, .Lamed, .Bet, .Vav]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 81 ∧ verseTotal .Hebrew v0_82 = 3869 := ⟨rfl, rfl⟩

/-- Exodus 4:15 (Pym 67, 5536). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .MemFinal],
    [.Pe, .Yod, .He, .Vav],
    [.Vav, .He, .Vav, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 67 ∧ verseTotal .Hebrew v0_83 = 5536 := ⟨rfl, rfl⟩

/-- Exodus 4:16 (Pym 46, 1637). -/
def v0_84 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh],
    [.He, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Pe, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 46 ∧ verseTotal .Hebrew v0_84 = 1637 := ⟨rfl, rfl⟩

/-- Exodus 4:17 (Pym 32, 3518). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Tet, .He],
    [.He, .Zayin, .He],
    [.Tav, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Tav, .Tav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 32 ∧ verseTotal .Hebrew v0_85 = 3518 := ⟨rfl, rfl⟩

/-- Exodus 4:18 (Pym 87, 5597). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Tav, .Resh],
    [.Het, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.He, .Ayin, .Vav, .Dalet, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Tav, .Resh, .Vav],
    [.Lamed, .Mem, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 87 ∧ verseTotal .Hebrew v0_86 = 5597 := ⟨rfl, rfl⟩

/-- Exodus 4:19 (Pym 54, 3777). -/
def v0_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Mem, .Dalet, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Shin, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 54 ∧ verseTotal .Hebrew v0_87 = 3777 := ⟨rfl, rfl⟩

/-- Exodus 4:20 (Pym 67, 4714). -/
def v0_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Kaf, .Bet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Het, .Mem, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Resh, .Tsadi, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Tet, .He],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 67 ∧ verseTotal .Hebrew v0_88 = 4714 := ⟨rfl, rfl⟩

/-- Exodus 4:21 (Pym 90, 6846). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Lamed, .Kaf, .Tav, .KafFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 90 ∧ verseTotal .Hebrew v0_89 = 6846 := ⟨rfl, rfl⟩

/-- Exodus 4:22 (Pym 32, 2160). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Yod],
    [.Bet, .Kaf, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 32 ∧ verseTotal .Hebrew v0_90 = 2160 := ⟨rfl, rfl⟩

/-- Exodus 4:23 (Pym 52, 3196). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Mem, .Alef, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Het, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Bet, .Kaf, .Resh, .KafFinal]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 52 ∧ verseTotal .Hebrew v0_91 = 3196 := ⟨rfl, rfl⟩

/-- Exodus 4:24 (Pym 34, 1700). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Mem, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Pe, .Gimel, .Shin, .He, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Qof, .Shin],
    [.He, .Mem, .Yod, .Tav, .Vav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 34 ∧ verseTotal .Hebrew v0_92 = 1700 := ⟨rfl, rfl⟩

/-- Exodus 4:25 (Pym 53, 5796). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Tsadi, .Pe, .Resh, .He],
    [.Tsadi, .Resh],
    [.Vav, .Tav, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Lamed, .Tav],
    [.Bet, .Nun, .He],
    [.Vav, .Tav, .Gimel, .Ayin],
    [.Lamed, .Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Het, .Tav, .NunFinal],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 53 ∧ verseTotal .Hebrew v0_93 = 5796 := ⟨rfl, rfl⟩

/-- Exodus 4:26 (Pym 26, 1744). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .PeFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Zayin],
    [.Alef, .Mem, .Resh, .He],
    [.Het, .Tav, .NunFinal],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Lamed, .Tav]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 26 ∧ verseTotal .Hebrew v0_94 = 1744 := ⟨rfl, rfl⟩

/-- Exodus 4:27 (Pym 57, 3178). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Pe, .Gimel, .Shin, .He, .Vav],
    [.Bet, .He, .Resh],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof],
    [.Lamed, .Vav]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 57 ∧ verseTotal .Hebrew v0_95 = 3178 := ⟨rfl, rfl⟩

/-- Exodus 4:28 (Pym 47, 4063). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Tav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 47 ∧ verseTotal .Hebrew v0_96 = 4063 := ⟨rfl, rfl⟩

/-- Exodus 4:29 (Pym 34, 2057). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 34 ∧ verseTotal .Hebrew v0_97 = 2057 := ⟨rfl, rfl⟩

/-- Exodus 4:30 (Pym 50, 3776). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Ayin, .Shin],
    [.He, .Alef, .Tav, .Tav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 50 ∧ verseTotal .Hebrew v0_98 = 3776 := ⟨rfl, rfl⟩

/-- Exodus 4:31 (Pym 57, 3573). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Yod],
    [.Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Dalet, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 57 ∧ verseTotal .Hebrew v0_99 = 3573 := ⟨rfl, rfl⟩

/-- Exodus 5:1 (Pym 65, 3539). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh],
    [.Bet, .Alef, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Het, .Gimel, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 65 ∧ verseTotal .Hebrew v0_100 = 3539 := ⟨rfl, rfl⟩

/-- Exodus 5:2 (Pym 66, 5361). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Vav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Lamed, .Het]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 66 ∧ verseTotal .Hebrew v0_101 = 5361 := ⟨rfl, rfl⟩

/-- Exodus 5:3 (Pym 82, 3923). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Nun, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Nun, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Nun, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Gimel, .Ayin, .Nun, .Vav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Alef, .Vav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 82 ∧ verseTotal .Hebrew v0_102 = 3923 := ⟨rfl, rfl⟩

/-- Exodus 5:4 (Pym 56, 3881). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Tav, .Pe, .Resh, .Yod, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Mem, .Ayin, .Shin, .Yod, .Vav],
    [.Lamed, .Kaf, .Vav],
    [.Lamed, .Samekh, .Bet, .Lamed, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 56 ∧ verseTotal .Hebrew v0_103 = 3881 := ⟨rfl, rfl⟩

/-- Exodus 5:5 (Pym 39, 3566). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .NunFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Tav, .He],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Samekh, .Bet, .Lamed, .Tav, .MemFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 39 ∧ verseTotal .Hebrew v0_104 = 3566 := ⟨rfl, rfl⟩

/-- Exodus 5:6 (Pym 39, 2666). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Nun, .Gimel, .Shin, .Yod, .MemFinal],
    [.Bet, .Ayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tet, .Resh, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 39 ∧ verseTotal .Hebrew v0_105 = 2666 := ⟨rfl, rfl⟩

/-- Exodus 5:7 (Pym 53, 4815). -/
def v0_106 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Samekh, .Pe, .Vav, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Tav, .Bet, .NunFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.He, .MemFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Qof, .Shin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Bet, .NunFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 53 ∧ verseTotal .Hebrew v0_106 = 4815 := ⟨rfl, rfl⟩

/-- Exodus 5:8 (Pym 92, 6883). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Tav, .Kaf, .Nun, .Tav],
    [.He, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Tav, .Shin, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Resh, .Ayin, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Resh, .Pe, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .MemFinal],
    [.Tsadi, .Ayin, .Qof, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Nun, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 92 ∧ verseTotal .Hebrew v0_107 = 6883 := ⟨rfl, rfl⟩

/-- Exodus 5:9 (Pym 39, 2658). -/
def v0_108 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Bet, .Dalet],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .He],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Shin, .Ayin, .Vav],
    [.Bet, .Dalet, .Bet, .Resh, .Yod],
    [.Shin, .Qof, .Resh]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 39 ∧ verseTotal .Hebrew v0_108 = 2658 := ⟨rfl, rfl⟩

/-- Exodus 5:10 (Pym 56, 3586). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Nun, .Gimel, .Shin, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Bet, .NunFinal]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 56 ∧ verseTotal .Hebrew v0_109 = 3586 := ⟨rfl, rfl⟩

/-- Exodus 5:11 (Pym 43, 3427). -/
def v0_110 : VerseOf .Hebrew := [
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Tav, .Bet, .NunFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Tsadi, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Gimel, .Resh, .Ayin],
    [.Mem, .Ayin, .Bet, .Dalet, .Tav, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 43 ∧ verseTotal .Hebrew v0_110 = 3427 := ⟨rfl, rfl⟩

/-- Exodus 5:12 (Pym 28, 2636). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .TsadiFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Shin, .Shin],
    [.Qof, .Shin],
    [.Lamed, .Tav, .Bet, .NunFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 28 ∧ verseTotal .Hebrew v0_111 = 2636 := ⟨rfl, rfl⟩

/-- Exodus 5:13 (Pym 48, 3089). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Gimel, .Shin, .Yod, .MemFinal],
    [.Alef, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed, .Vav],
    [.Mem, .Ayin, .Shin, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.He, .Tav, .Bet, .NunFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 48 ∧ verseTotal .Hebrew v0_112 = 3089 := ⟨rfl, rfl⟩

/-- Exodus 5:14 (Pym 78, 5865). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Shin, .Tet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.Nun, .Gimel, .Shin, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Lamed, .Alef],
    [.Kaf, .Lamed, .Yod, .Tav, .MemFinal],
    [.Het, .Qof, .Kaf, .MemFinal],
    [.Lamed, .Lamed, .Bet, .NunFinal],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal],
    [.Gimel, .MemFinal],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Gimel, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 78 ∧ verseTotal .Hebrew v0_113 = 5865 := ⟨rfl, rfl⟩

/-- Exodus 5:15 (Pym 48, 3097). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Shin, .Tet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .He],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 48 ∧ verseTotal .Hebrew v0_114 = 3097 := ⟨rfl, rfl⟩

/-- Exodus 5:16 (Pym 53, 2876). -/
def v0_115 : VerseOf .Hebrew := [
    [.Tav, .Bet, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Shin, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Kaf, .Yod, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 53 ∧ verseTotal .Hebrew v0_115 = 2876 := ⟨rfl, rfl⟩

/-- Exodus 5:17 (Pym 44, 2593). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Nun, .Resh, .Pe, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Resh, .Pe, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Lamed, .Kaf, .He],
    [.Nun, .Zayin, .Bet, .Het, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 44 ∧ verseTotal .Hebrew v0_116 = 2593 := ⟨rfl, rfl⟩

/-- Exodus 5:18 (Pym 37, 3172). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Tav, .Bet, .NunFinal],
    [.Lamed, .Alef],
    [.Yod, .Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Tav, .Kaf, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .Tav, .Nun, .Vav]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 37 ∧ verseTotal .Hebrew v0_117 = 3172 := ⟨rfl, rfl⟩

/-- Exodus 5:19 (Pym 52, 3557). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Shin, .Tet, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Resh, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Resh, .Ayin, .Vav],
    [.Mem, .Lamed, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Bet, .Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 52 ∧ verseTotal .Hebrew v0_118 = 3557 := ⟨rfl, rfl⟩

/-- Exodus 5:20 (Pym 41, 3876). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 41 ∧ verseTotal .Hebrew v0_119 = 3876 := ⟨rfl, rfl⟩

/-- Exodus 5:21 (Pym 79, 5202). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Het, .Resh, .Bet],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Lamed, .He, .Resh, .Gimel, .Nun, .Vav]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 79 ∧ verseTotal .Hebrew v0_120 = 5202 := ⟨rfl, rfl⟩

/-- Exodus 5:22 (Pym 47, 2839). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Mem, .He],
    [.He, .Resh, .Ayin, .Tav, .He],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Shin, .Lamed, .Het, .Tav, .Nun, .Yod]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 47 ∧ verseTotal .Hebrew v0_121 = 2839 := ⟨rfl, rfl⟩

/-- Exodus 5:23 (Pym 46, 3101). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Alef, .Zayin],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .KafFinal],
    [.He, .Resh, .Ayin],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Tsadi, .Lamed],
    [.Lamed, .Alef],
    [.He, .Tsadi, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 46 ∧ verseTotal .Hebrew v0_122 = 3101 := ⟨rfl, rfl⟩

/-- Exodus 6:1 (Pym 65, 4588). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Tav, .He],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Ayin, .Shin, .He],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Yod, .Gimel, .Resh, .Shin, .MemFinal],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 65 ∧ verseTotal .Hebrew v0_123 = 4588 := ⟨rfl, rfl⟩

/-- Exodus 6:2 (Pym 31, 1075). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 31 ∧ verseTotal .Hebrew v0_124 = 1075 := ⟨rfl, rfl⟩

/-- Exodus 6:3 (Pym 49, 2320). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Vav, .Shin, .Mem, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin, .Tav, .Yod],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 49 ∧ verseTotal .Hebrew v0_125 = 2320 := ⟨rfl, rfl⟩

/-- Exodus 6:4 (Pym 52, 5562). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Resh, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Resh, .Vav],
    [.Bet, .He]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 52 ∧ verseTotal .Hebrew v0_126 = 5562 := ⟨rfl, rfl⟩

/-- Exodus 6:5 (Pym 54, 5230). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Alef, .Qof, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 54 ∧ verseTotal .Hebrew v0_127 = 5230 := ⟨rfl, rfl⟩

/-- Exodus 6:6 (Pym 94, 7128). -/
def v0_128 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Samekh, .Bet, .Lamed, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Tav, .MemFinal],
    [.Vav, .Gimel, .Alef, .Lamed, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 94 ∧ verseTotal .Hebrew v0_128 = 7128 := ⟨rfl, rfl⟩

/-- Exodus 6:7 (Pym 75, 4934). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Mem, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Samekh, .Bet, .Lamed, .Vav, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 75 ∧ verseTotal .Hebrew v0_129 = 4934 := ⟨rfl, rfl⟩

/-- Exodus 6:8 (Pym 75, 6869). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Vav, .Resh, .Shin, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 75 ∧ verseTotal .Hebrew v0_130 = 6869 := ⟨rfl, rfl⟩

/-- Exodus 6:9 (Pym 48, 3276). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .Qof, .Tsadi, .Resh],
    [.Resh, .Vav, .Het],
    [.Vav, .Mem, .Ayin, .Bet, .Dalet, .He],
    [.Qof, .Shin, .He]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 48 ∧ verseTotal .Hebrew v0_131 = 3276 := ⟨rfl, rfl⟩

/-- Exodus 6:10 (Pym 18, 895). -/
def v0_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 18 ∧ verseTotal .Hebrew v0_132 = 895 := ⟨rfl, rfl⟩

/-- Exodus 6:11 (Pym 39, 2760). -/
def v0_133 : VerseOf .Hebrew := [
    [.Bet, .Alef],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 39 ∧ verseTotal .Hebrew v0_133 = 2760 := ⟨rfl, rfl⟩

/-- Exodus 6:12 (Pym 65, 4249). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Ayin, .Resh, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 65 ∧ verseTotal .Hebrew v0_134 = 4249 := ⟨rfl, rfl⟩

/-- Exodus 6:13 (Pym 76, 4422). -/
def v0_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 76 ∧ verseTotal .Hebrew v0_135 = 4422 := ⟨rfl, rfl⟩

/-- Exodus 6:14 (Pym 62, 4446). -/
def v0_136 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Bet, .Kaf, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Nun, .Vav, .KafFinal],
    [.Vav, .Pe, .Lamed, .Vav, .Alef],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Resh, .Mem, .Yod],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 62 ∧ verseTotal .Hebrew v0_136 = 4446 := ⟨rfl, rfl⟩

/-- Exodus 6:15 (Pym 59, 3483). -/
def v0_137 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Yod, .Mem, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Alef, .He, .Dalet],
    [.Vav, .Yod, .Kaf, .Yod, .NunFinal],
    [.Vav, .Tsadi, .Het, .Resh],
    [.Vav, .Shin, .Alef, .Vav, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod, .Tav],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 59 ∧ verseTotal .Hebrew v0_137 = 3483 := ⟨rfl, rfl⟩

/-- Exodus 6:16 (Pym 60, 5626). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Lamed, .Tav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .He, .Tav],
    [.Vav, .Mem, .Resh, .Resh, .Yod],
    [.Vav, .Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 60 ∧ verseTotal .Hebrew v0_138 = 5626 := ⟨rfl, rfl⟩

/-- Exodus 6:17 (Pym 24, 2037). -/
def v0_139 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod],
    [.Gimel, .Resh, .Shin, .Vav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Vav, .Shin, .Mem, .Ayin, .Yod],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 24 ∧ verseTotal .Hebrew v0_139 = 2037 := ⟨rfl, rfl⟩

/-- Exodus 6:18 (Pym 54, 4647). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .He, .Tav],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Vav, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Vav, .Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Qof, .He, .Tav],
    [.Shin, .Lamed, .Shin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 54 ∧ verseTotal .Hebrew v0_140 = 4647 := ⟨rfl, rfl⟩

/-- Exodus 6:19 (Pym 35, 2787). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Resh, .Resh, .Yod],
    [.Mem, .Het, .Lamed, .Yod],
    [.Vav, .Mem, .Vav, .Shin, .Yod],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Tav, .Lamed, .Dalet, .Tav, .MemFinal]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 35 ∧ verseTotal .Hebrew v0_141 = 2787 := ⟨rfl, rfl⟩

/-- Exodus 6:20 (Pym 70, 6192). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Vav, .Kaf, .Bet, .Dalet],
    [.Dalet, .Dalet, .Tav, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Ayin, .Mem, .Resh, .MemFinal],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .Alef, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 70 ∧ verseTotal .Hebrew v0_142 = 6192 := ⟨rfl, rfl⟩

/-- Exodus 6:21 (Pym 20, 1063). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Tsadi, .He, .Resh],
    [.Qof, .Resh, .Het],
    [.Vav, .Nun, .Pe, .Gimel],
    [.Vav, .Zayin, .Kaf, .Resh, .Yod]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 20 ∧ verseTotal .Hebrew v0_143 = 1063 := ⟨rfl, rfl⟩

/-- Exodus 6:22 (Pym 25, 1500). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Zayin, .Yod, .Alef, .Lamed],
    [.Mem, .Yod, .Shin, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed, .Tsadi, .Pe, .NunFinal],
    [.Vav, .Samekh, .Tav, .Resh, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 25 ∧ verseTotal .Hebrew v0_144 = 1500 := ⟨rfl, rfl⟩

/-- Exodus 6:23 (Pym 74, 6105). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Bet, .Ayin],
    [.Bet, .Tav],
    [.Ayin, .Mem, .Yod, .Nun, .Dalet, .Bet],
    [.Alef, .Het, .Vav, .Tav],
    [.Nun, .Het, .Shin, .Vav, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Yod, .Tav, .Mem, .Resh]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 74 ∧ verseTotal .Hebrew v0_145 = 6105 := ⟨rfl, rfl⟩

/-- Exodus 6:24 (Pym 37, 2186). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Alef, .Samekh, .Yod, .Resh],
    [.Vav, .Alef, .Lamed, .Qof, .Nun, .He],
    [.Vav, .Alef, .Bet, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Qof, .Resh, .Het, .Yod]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 37 ∧ verseTotal .Hebrew v0_146 = 2186 := ⟨rfl, rfl⟩

/-- Exodus 6:25 (Pym 70, 4832). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.Bet, .NunFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Qof, .Het],
    [.Lamed, .Vav],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Pe, .Vav, .Tet, .Yod, .Alef, .Lamed],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod, .Nun, .Het, .Samekh],
    [.Alef, .Lamed, .He],
    [.Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 70 ∧ verseTotal .Hebrew v0_147 = 4832 := ⟨rfl, rfl⟩

/-- Exodus 6:26 (Pym 56, 3928). -/
def v0_148 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Alef, .He, .Resh, .NunFinal],
    [.Vav, .Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Tav, .MemFinal]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 56 ∧ verseTotal .Hebrew v0_148 = 3928 := ⟨rfl, rfl⟩

/-- Exodus 6:27 (Pym 56, 3387). -/
def v0_149 : VerseOf .Hebrew := [
    [.He, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 56 ∧ verseTotal .Hebrew v0_149 = 3387 := ⟨rfl, rfl⟩

/-- Exodus 6:28 (Pym 29, 1370). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 29 ∧ verseTotal .Hebrew v0_150 = 1370 := ⟨rfl, rfl⟩

/-- Exodus 6:29 (Pym 59, 3324). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 59 ∧ verseTotal .Hebrew v0_151 = 3324 := ⟨rfl, rfl⟩

/-- Exodus 6:30 (Pym 44, 2897). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Resh, .Lamed],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 44 ∧ verseTotal .Hebrew v0_152 = 2897 := ⟨rfl, rfl⟩

/-- Exodus 7:1 (Pym 50, 2630). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Bet, .Yod, .Alef, .KafFinal]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 50 ∧ verseTotal .Hebrew v0_153 = 2630 := ⟨rfl, rfl⟩

/-- Exodus 7:2 (Pym 56, 4669). -/
def v0_154 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Tav, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .KafFinal],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 56 ∧ verseTotal .Hebrew v0_154 = 4669 := ⟨rfl, rfl⟩

/-- Exodus 7:3 (Pym 46, 4722). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Qof, .Shin, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Tav, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Mem, .Vav, .Pe, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 46 ∧ verseTotal .Hebrew v0_155 = 4722 := ⟨rfl, rfl⟩

/-- Exodus 7:4 (Pym 78, 6361). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 78 ∧ verseTotal .Hebrew v0_156 = 6361 := ⟨rfl, rfl⟩

/-- Exodus 7:5 (Pym 58, 3997). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Tet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 58 ∧ verseTotal .Hebrew v0_157 = 3997 := ⟨rfl, rfl⟩

/-- Exodus 7:6 (Pym 31, 2528). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 31 ∧ verseTotal .Hebrew v0_158 = 2528 := ⟨rfl, rfl⟩

/-- Exodus 7:7 (Pym 44, 3577). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Vav, .Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Dalet, .Bet, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 44 ∧ verseTotal .Hebrew v0_159 = 3577 := ⟨rfl, rfl⟩

/-- Exodus 7:8 (Pym 25, 1223). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 25 ∧ verseTotal .Hebrew v0_160 = 1223 := ⟨rfl, rfl⟩

/-- Exodus 7:9 (Pym 67, 4998). -/
def v0_161 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Kaf, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Vav, .Pe, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Tet, .KafFinal],
    [.Vav, .He, .Shin, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Yod, .He, .Yod],
    [.Lamed, .Tav, .Nun, .Yod, .NunFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 67 ∧ verseTotal .Hebrew v0_161 = 4998 := ⟨rfl, rfl⟩

/-- Exodus 7:10 (Pym 78, 4569). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Tet, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Tav, .Nun, .Yod, .NunFinal]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 78 ∧ verseTotal .Hebrew v0_162 = 4569 := ⟨rfl, rfl⟩

/-- Exodus 7:11 (Pym 53, 2687). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Gimel, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Kaf, .Shin, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.He, .MemFinal],
    [.Het, .Resh, .Tet, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .He, .Tet, .Yod, .He, .MemFinal],
    [.Kaf, .NunFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 53 ∧ verseTotal .Hebrew v0_163 = 2687 := ⟨rfl, rfl⟩

/-- Exodus 7:12 (Pym 43, 2688). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tet, .He, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Tav, .Nun, .Yod, .Nun, .MemFinal],
    [.Vav, .Yod, .Bet, .Lamed, .Ayin],
    [.Mem, .Tet, .He],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Tet, .Tav, .MemFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 43 ∧ verseTotal .Hebrew v0_164 = 2688 := ⟨rfl, rfl⟩

/-- Exodus 7:13 (Pym 32, 1794). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 32 ∧ verseTotal .Hebrew v0_165 = 1794 := ⟨rfl, rfl⟩

/-- Exodus 7:14 (Pym 33, 1646). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .Bet, .Dalet],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Alef, .NunFinal],
    [.Lamed, .Shin, .Lamed, .Het],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 33 ∧ verseTotal .Hebrew v0_166 = 1646 := ⟨rfl, rfl⟩

/-- Exodus 7:15 (Pym 66, 5035). -/
def v0_167 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Bet, .Qof, .Resh],
    [.He, .Nun, .He],
    [.Yod, .Tsadi, .Alef],
    [.He, .Mem, .Yod, .Mem, .He],
    [.Vav, .Nun, .Tsadi, .Bet, .Tav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .He, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .He, .Pe, .KafFinal],
    [.Lamed, .Nun, .Het, .Shin],
    [.Tav, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 66 ∧ verseTotal .Hebrew v0_167 = 5035 := ⟨rfl, rfl⟩

/-- Exodus 7:16 (Pym 70, 4088). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Ayin, .Dalet],
    [.Kaf, .He]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 70 ∧ verseTotal .Hebrew v0_168 = 4088 := ⟨rfl, rfl⟩

/-- Exodus 7:17 (Pym 68, 3232). -/
def v0_169 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Kaf, .He],
    [.Bet, .Mem, .Tet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Yod],
    [.Ayin, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Alef, .Resh],
    [.Vav, .Nun, .He, .Pe, .Kaf, .Vav],
    [.Lamed, .Dalet, .MemFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 68 ∧ verseTotal .Hebrew v0_169 = 3232 := ⟨rfl, rfl⟩

/-- Exodus 7:18 (Pym 48, 4113). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Alef, .Resh],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .Shin],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Nun, .Lamed, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 48 ∧ verseTotal .Hebrew v0_170 = 4113 := ⟨rfl, rfl⟩

/-- Exodus 7:19 (Pym 122, 5069). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het],
    [.Mem, .Tet, .KafFinal],
    [.Vav, .Nun, .Tet, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Alef, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Gimel, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .He],
    [.Mem, .Yod, .Mem, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Dalet, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Dalet, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 122 ∧ verseTotal .Hebrew v0_171 = 5069 := ⟨rfl, rfl⟩

/-- Exodus 7:20 (Pym 92, 5128). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Resh, .MemFinal],
    [.Bet, .Mem, .Tet, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Alef, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .He, .Pe, .Kaf, .Vav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Alef, .Resh],
    [.Lamed, .Dalet, .MemFinal]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 92 ∧ verseTotal .Hebrew v0_172 = 5128 := ⟨rfl, rfl⟩

/-- Exodus 7:21 (Pym 68, 4535). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .He, .Dalet, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Alef, .Resh],
    [.Mem, .Tav, .He],
    [.Vav, .Yod, .Bet, .Alef, .Shin],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Dalet, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 68 ∧ verseTotal .Hebrew v0_173 = 4535 := ⟨rfl, rfl⟩

/-- Exodus 7:22 (Pym 55, 2999). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Het, .Resh, .Tet, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Tet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 55 ∧ verseTotal .Hebrew v0_174 = 2999 := ⟨rfl, rfl⟩

/-- Exodus 7:23 (Pym 32, 2225). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Gimel, .MemFinal],
    [.Lamed, .Zayin, .Alef, .Tav]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 32 ∧ verseTotal .Hebrew v0_175 = 2225 := ⟨rfl, rfl⟩

/-- Exodus 7:24 (Pym 51, 4269). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Samekh, .Bet, .Yod, .Bet, .Tav],
    [.He, .Yod, .Alef, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .Shin, .Tav, .Tav],
    [.Mem, .Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 51 ∧ verseTotal .Hebrew v0_176 = 4269 := ⟨rfl, rfl⟩

/-- Exodus 7:25 (Pym 31, 2252). -/
def v0_177 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Kaf, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Alef, .Resh]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 31 ∧ verseTotal .Hebrew v0_177 = 2252 := ⟨rfl, rfl⟩

/-- Exodus 7:26 (Pym 55, 3045). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 55 ∧ verseTotal .Hebrew v0_178 = 3045 := ⟨rfl, rfl⟩

/-- Exodus 7:27 (Pym 40, 2194). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Alef, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Shin, .Lamed, .Het],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Gimel, .PeFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Bet, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 40 ∧ verseTotal .Hebrew v0_179 = 2194 := ⟨rfl, rfl⟩

/-- Exodus 7:28 (Pym 78, 5387). -/
def v0_180 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .TsadiFinal],
    [.He, .Yod, .Alef, .Resh],
    [.Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Het, .Dalet, .Resh],
    [.Mem, .Shin, .Kaf, .Bet, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Tet, .Tav, .KafFinal],
    [.Vav, .Bet, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Bet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Tav, .Nun, .Vav, .Resh, .Yod, .KafFinal],
    [.Vav, .Bet, .Mem, .Shin, .Alef, .Resh, .Vav, .Tav, .Yod, .KafFinal]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 78 ∧ verseTotal .Hebrew v0_180 = 5387 := ⟨rfl, rfl⟩

/-- Exodus 7:29 (Pym 30, 950). -/
def v0_181 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Kaf, .He],
    [.Vav, .Bet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 30 ∧ verseTotal .Hebrew v0_181 = 950 := ⟨rfl, rfl⟩

/-- Exodus 8:1 (Pym 83, 4870). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Mem, .Tet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .He, .Resh, .Tav],
    [.Ayin, .Lamed],
    [.He, .Yod, .Alef, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Gimel, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 83 ∧ verseTotal .Hebrew v0_182 = 4870 := ⟨rfl, rfl⟩

/-- Exodus 8:2 (Pym 47, 3795). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .Mem, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Ayin, .Lamed],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin],
    [.Vav, .Tav, .Kaf, .Samekh],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 47 ∧ verseTotal .Hebrew v0_183 = 3795 := ⟨rfl, rfl⟩

/-- Exodus 8:3 (Pym 45, 2663). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Bet, .Lamed, .Tet, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 45 ∧ verseTotal .Hebrew v0_184 = 2663 := ⟨rfl, rfl⟩

/-- Exodus 8:4 (Pym 79, 4386). -/
def v0_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Tav, .Yod, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Samekh, .Resh],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Mem, .Ayin, .Mem, .Yod],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 79 ∧ verseTotal .Hebrew v0_185 = 4386 := ⟨rfl, rfl⟩

/-- Exodus 8:5 (Pym 79, 6513). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.He, .Tav, .Pe, .Alef, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Tav, .Yod],
    [.Alef, .Ayin, .Tav, .Yod, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Mem, .KafFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Mem, .Bet, .Tav, .Yod, .KafFinal],
    [.Resh, .Qof],
    [.Bet, .Yod, .Alef, .Resh],
    [.Tav, .Shin, .Alef, .Resh, .Nun, .He]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 79 ∧ verseTotal .Hebrew v0_186 = 6513 := ⟨rfl, rfl⟩

/-- Exodus 8:6 (Pym 42, 1941). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Het, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 42 ∧ verseTotal .Hebrew v0_187 = 1941 := ⟨rfl, rfl⟩

/-- Exodus 8:7 (Pym 45, 3146). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Resh, .Vav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Mem, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Mem, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Mem, .Ayin, .Mem, .KafFinal],
    [.Resh, .Qof],
    [.Bet, .Yod, .Alef, .Resh],
    [.Tav, .Shin, .Alef, .Resh, .Nun, .He]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 45 ∧ verseTotal .Hebrew v0_188 = 3146 := ⟨rfl, rfl⟩

/-- Exodus 8:8 (Pym 56, 3928). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 56 ∧ verseTotal .Hebrew v0_189 = 3928 := ⟨rfl, rfl⟩

/-- Exodus 8:9 (Pym 49, 4089). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.He, .Tsadi, .Pe, .Resh, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Tsadi, .Resh, .Tav],
    [.Vav, .Mem, .NunFinal],
    [.He, .Shin, .Dalet, .Tav]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 49 ∧ verseTotal .Hebrew v0_190 = 4089 := ⟨rfl, rfl⟩

/-- Exodus 8:10 (Pym 26, 2336). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Het, .Mem, .Resh, .MemFinal],
    [.Het, .Mem, .Resh, .MemFinal],
    [.Vav, .Tav, .Bet, .Alef, .Shin],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 26 ∧ verseTotal .Hebrew v0_191 = 2336 := ⟨rfl, rfl⟩

/-- Exodus 8:11 (Pym 50, 2998). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.He, .Yod, .Tav, .He],
    [.He, .Resh, .Vav, .Het, .He],
    [.Vav, .He, .Kaf, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 50 ∧ verseTotal .Hebrew v0_192 = 2998 := ⟨rfl, rfl⟩

/-- Exodus 8:12 (Pym 62, 3688). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Mem, .Tet, .KafFinal],
    [.Vav, .He, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .Nun, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 62 ∧ verseTotal .Hebrew v0_193 = 3688 := ⟨rfl, rfl⟩

/-- Exodus 8:13 (Pym 81, 4511). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Tet],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Tet, .He, .Vav],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Kaf, .Nun, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Yod, .He],
    [.Kaf, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 81 ∧ verseTotal .Hebrew v0_194 = 4511 := ⟨rfl, rfl⟩

/-- Exodus 8:14 (Pym 58, 2284). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Bet, .Lamed, .Tet, .Yod, .He, .MemFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.He, .Kaf, .Nun, .MemFinal],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 58 ∧ verseTotal .Hebrew v0_195 = 2284 := ⟨rfl, rfl⟩

/-- Exodus 8:15 (Pym 63, 3016). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tsadi, .Bet, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 63 ∧ verseTotal .Hebrew v0_196 = 3016 := ⟨rfl, rfl⟩

/-- Exodus 8:16 (Pym 79, 4229). -/
def v0_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Nun, .He],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.He, .Mem, .Yod, .Mem, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Lamed, .Het],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 79 ∧ verseTotal .Hebrew v0_197 = 4229 := ⟨rfl, rfl⟩

/-- Exodus 8:17 (Pym 88, 5264). -/
def v0_198 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Mem, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Shin, .Lamed, .Yod, .Het],
    [.Bet, .KafFinal],
    [.Vav, .Bet, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Bet, .Ayin, .Mem, .KafFinal],
    [.Vav, .Bet, .Bet, .Tav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Bet, .Tav, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.He, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 88 ∧ verseTotal .Hebrew v0_198 = 5264 := ⟨rfl, rfl⟩

/-- Exodus 8:18 (Pym 74, 5397). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Lamed, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Yod],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Shin, .MemFinal],
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 74 ∧ verseTotal .Hebrew v0_199 = 5397 := ⟨rfl, rfl⟩

/-- Exodus 8:19 (Pym 35, 2351). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Pe, .Dalet, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Mem, .Het, .Resh],
    [.Yod, .He, .Yod, .He],
    [.He, .Alef, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 35 ∧ verseTotal .Hebrew v0_200 = 2351 := ⟨rfl, rfl⟩

/-- Exodus 8:20 (Pym 65, 4671). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Resh, .Bet],
    [.Kaf, .Bet, .Dalet],
    [.Bet, .Yod, .Tav, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Het, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 65 ∧ verseTotal .Hebrew v0_201 = 4671 := ⟨rfl, rfl⟩

/-- Exodus 8:21 (Pym 43, 2105). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Zayin, .Bet, .Het, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 43 ∧ verseTotal .Hebrew v0_202 = 2105 := ⟨rfl, rfl⟩

/-- Exodus 8:22 (Pym 82, 5437). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.He, .NunFinal],
    [.Nun, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Qof, .Lamed, .Nun, .Vav]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 82 ∧ verseTotal .Hebrew v0_203 = 5437 := ⟨rfl, rfl⟩

/-- Exodus 8:23 (Pym 49, 2808). -/
def v0_204 : VerseOf .Hebrew := [
    [.Dalet, .Resh, .KafFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Nun, .Lamed, .KafFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Zayin, .Bet, .Het, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Nun, .Vav]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 49 ∧ verseTotal .Hebrew v0_204 = 2808 := ⟨rfl, rfl⟩

/-- Exodus 8:24 (Pym 71, 4991). -/
def v0_205 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Bet, .Het, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Resh, .Qof],
    [.He, .Resh, .Het, .Qof],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Het, .Yod, .Qof, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.He, .Ayin, .Tav, .Yod, .Resh, .Vav],
    [.Bet, .Ayin, .Dalet, .Yod]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 71 ∧ verseTotal .Hebrew v0_205 = 4991 := ⟨rfl, rfl⟩

/-- Exodus 8:25 (Pym 98, 6348). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Ayin, .Tav, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Samekh, .Resh],
    [.He, .Ayin, .Resh, .Bet],
    [.Mem, .Pe, .Resh, .Ayin, .He],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Mem, .Vav],
    [.Mem, .Het, .Resh],
    [.Resh, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Samekh, .PeFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Tav, .Lamed],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 98 ∧ verseTotal .Hebrew v0_206 = 6348 := ⟨rfl, rfl⟩

/-- Exodus 8:26 (Pym 25, 1700). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 25 ∧ verseTotal .Hebrew v0_207 = 1700 := ⟨rfl, rfl⟩

/-- Exodus 8:27 (Pym 48, 2820). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Samekh, .Resh],
    [.He, .Ayin, .Resh, .Bet],
    [.Mem, .Pe, .Resh, .Ayin, .He],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Mem, .Ayin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 48 ∧ verseTotal .Hebrew v0_208 = 2820 := ⟨rfl, rfl⟩

/-- Exodus 8:28 (Pym 35, 2375). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Bet, .Dalet],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 35 ∧ verseTotal .Hebrew v0_209 = 2375 := ⟨rfl, rfl⟩

/-- Exodus 9:1 (Pym 65, 3383). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 65 ∧ verseTotal .Hebrew v0_210 = 3383 := ⟨rfl, rfl⟩

/-- Exodus 9:2 (Pym 26, 1249). -/
def v0_211 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Alef, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Vav, .Ayin, .Vav, .Dalet, .KafFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 26 ∧ verseTotal .Hebrew v0_211 = 1249 := ⟨rfl, rfl⟩

/-- Exodus 9:3 (Pym 61, 2483). -/
def v0_212 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Yod, .He],
    [.Bet, .Mem, .Qof, .Nun, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Bet, .Het, .Mem, .Resh, .Yod, .MemFinal],
    [.Bet, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Bet, .Tsadi, .Alef, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 61 ∧ verseTotal .Hebrew v0_212 = 2483 := ⟨rfl, rfl⟩

/-- Exodus 9:4 (Pym 56, 3015). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Qof, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Mem, .Qof, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 56 ∧ verseTotal .Hebrew v0_213 = 3015 := ⟨rfl, rfl⟩

/-- Exodus 9:5 (Pym 38, 1953). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Het, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 38 ∧ verseTotal .Hebrew v0_214 = 1953 := ⟨rfl, rfl⟩

/-- Exodus 9:6 (Pym 58, 4138). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Mem, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Qof, .Nun, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Mem, .Tav],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 58 ∧ verseTotal .Hebrew v0_215 = 4138 := ⟨rfl, rfl⟩

/-- Exodus 9:7 (Pym 54, 3429). -/
def v0_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .He, .Nun, .He],
    [.Lamed, .Alef],
    [.Mem, .Tav],
    [.Mem, .Mem, .Qof, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Yod, .Kaf, .Bet, .Dalet],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 54 ∧ verseTotal .Hebrew v0_216 = 3429 := ⟨rfl, rfl⟩

/-- Exodus 9:8 (Pym 66, 3494). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Alef],
    [.Het, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Pe, .Yod, .Het],
    [.Kaf, .Bet, .Shin, .NunFinal],
    [.Vav, .Zayin, .Resh, .Qof, .Vav],
    [.Mem, .Shin, .He],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 66 ∧ verseTotal .Hebrew v0_217 = 3494 := ⟨rfl, rfl⟩

/-- Exodus 9:9 (Pym 63, 3273). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Bet, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Lamed, .Shin, .Het, .Yod, .NunFinal],
    [.Pe, .Resh, .Het],
    [.Alef, .Bet, .Ayin, .Bet, .Ayin, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 63 ∧ verseTotal .Hebrew v0_218 = 3273 := ⟨rfl, rfl⟩

/-- Exodus 9:10 (Pym 73, 4481). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod, .Het],
    [.He, .Kaf, .Bet, .Shin, .NunFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Zayin, .Resh, .Qof],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .He],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Het, .Yod, .NunFinal],
    [.Alef, .Bet, .Ayin, .Bet, .Ayin, .Tav],
    [.Pe, .Resh, .Het],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 73 ∧ verseTotal .Hebrew v0_219 = 4481 := ⟨rfl, rfl⟩

/-- Exodus 9:11 (Pym 59, 2787). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.He, .Het, .Resh, .Tet, .Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Shin, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.He, .Shin, .Het, .Yod, .NunFinal],
    [.Bet, .Het, .Resh, .Tet, .Mem, .MemFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 59 ∧ verseTotal .Hebrew v0_220 = 2787 := ⟨rfl, rfl⟩

/-- Exodus 9:12 (Pym 43, 2597). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 43 ∧ verseTotal .Hebrew v0_221 = 2597 := ⟨rfl, rfl⟩

/-- Exodus 9:13 (Pym 79, 4736). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 79 ∧ verseTotal .Hebrew v0_222 = 4736 := ⟨rfl, rfl⟩

/-- Exodus 9:14 (Pym 66, 3666). -/
def v0_223 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Gimel, .Pe, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Bet, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Bet, .Ayin, .Mem, .KafFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Nun, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 66 ∧ verseTotal .Hebrew v0_223 = 3666 := ⟨rfl, rfl⟩

/-- Exodus 9:15 (Pym 43, 3701). -/
def v0_224 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Vav, .Alef, .KafFinal],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Tav, .Kaf, .Het, .Dalet],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 43 ∧ verseTotal .Hebrew v0_224 = 3701 := ⟨rfl, rfl⟩

/-- Exodus 9:16 (Pym 53, 3899). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Zayin, .Alef, .Tav],
    [.He, .Ayin, .Mem, .Dalet, .Tav, .Yod, .KafFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Resh, .Alef, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Het, .Yod],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Samekh, .Pe, .Resh],
    [.Shin, .Mem, .Yod],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 53 ∧ verseTotal .Hebrew v0_225 = 3899 := ⟨rfl, rfl⟩

/-- Exodus 9:17 (Pym 23, 1638). -/
def v0_226 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .KafFinal],
    [.Mem, .Samekh, .Tav, .Vav, .Lamed, .Lamed],
    [.Bet, .Ayin, .Mem, .Yod],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 23 ∧ verseTotal .Hebrew v0_226 = 1638 := ⟨rfl, rfl⟩

/-- Exodus 9:18 (Pym 60, 3250). -/
def v0_227 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Mem, .Tet, .Yod, .Resh],
    [.Kaf, .Ayin, .Tav],
    [.Mem, .Het, .Resh],
    [.Bet, .Resh, .Dalet],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Samekh, .Dalet, .He],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Tav, .He]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 60 ∧ verseTotal .Hebrew v0_227 = 3250 := ⟨rfl, rfl⟩

/-- Exodus 9:19 (Pym 81, 5585). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Lamed, .Het],
    [.He, .Ayin, .Zayin],
    [.Alef, .Tav],
    [.Mem, .Qof, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Samekh, .PeFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Ayin, .Lamed, .He, .MemFinal],
    [.He, .Bet, .Resh, .Dalet],
    [.Vav, .Mem, .Tav, .Vav]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 81 ∧ verseTotal .Hebrew v0_228 = 5585 := ⟨rfl, rfl⟩

/-- Exodus 9:20 (Pym 48, 3044). -/
def v0_229 : VerseOf .Hebrew := [
    [.He, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Nun, .Yod, .Samekh],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Tav, .Yod, .MemFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 48 ∧ verseTotal .Hebrew v0_229 = 3044 := ⟨rfl, rfl⟩

/-- Exodus 9:21 (Pym 44, 2686). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .MemFinal],
    [.Lamed, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 44 ∧ verseTotal .Hebrew v0_230 = 2686 := ⟨rfl, rfl⟩

/-- Exodus 9:22 (Pym 82, 4441). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 82 ∧ verseTotal .Hebrew v0_231 = 4441 := ⟨rfl, rfl⟩

/-- Exodus 9:23 (Pym 67, 4926). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Tet, .He, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Qof, .Lamed, .Tav],
    [.Vav, .Bet, .Resh, .Dalet],
    [.Vav, .Tav, .He, .Lamed, .KafFinal],
    [.Alef, .Shin],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Mem, .Tet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Resh, .Dalet],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 67 ∧ verseTotal .Hebrew v0_232 = 4926 := ⟨rfl, rfl⟩

/-- Exodus 9:24 (Pym 64, 4095). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Resh, .Dalet],
    [.Vav, .Alef, .Shin],
    [.Mem, .Tav, .Lamed, .Qof, .Het, .Tav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Bet, .Resh, .Dalet],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Zayin],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Gimel, .Vav, .Yod]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 64 ∧ verseTotal .Hebrew v0_233 = 4095 := ⟨rfl, rfl⟩

/-- Exodus 9:25 (Pym 73, 5267). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .KafFinal],
    [.He, .Bet, .Resh, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.He, .Shin, .Dalet, .He],
    [.He, .Kaf, .He],
    [.He, .Bet, .Resh, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Shin, .Bet, .Resh]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 73 ∧ verseTotal .Hebrew v0_234 = 5267 := ⟨rfl, rfl⟩

/-- Exodus 9:26 (Pym 30, 2647). -/
def v0_235 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .Resh, .Dalet]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 30 ∧ verseTotal .Hebrew v0_235 = 2647 := ⟨rfl, rfl⟩

/-- Exodus 9:27 (Pym 65, 3702). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .Ayin, .Mem, .Yod],
    [.He, .Resh, .Shin, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 65 ∧ verseTotal .Hebrew v0_236 = 3702 := ⟨rfl, rfl⟩

/-- Exodus 9:28 (Pym 53, 3827). -/
def v0_237 : VerseOf .Hebrew := [
    [.He, .Ayin, .Tav, .Yod, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Resh, .Bet],
    [.Mem, .He, .Yod, .Tav],
    [.Qof, .Lamed, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Dalet],
    [.Vav, .Alef, .Shin, .Lamed, .Het, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Mem, .Dalet]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 53 ∧ verseTotal .Hebrew v0_237 = 3827 := ⟨rfl, rfl⟩

/-- Exodus 9:29 (Pym 81, 5058). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Shin, .He],
    [.Kaf, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Pe, .Resh, .Shin],
    [.Alef, .Tav],
    [.Kaf, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Qof, .Lamed, .Vav, .Tav],
    [.Yod, .Het, .Dalet, .Lamed, .Vav, .NunFinal],
    [.Vav, .He, .Bet, .Resh, .Dalet],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 81 ∧ verseTotal .Hebrew v0_238 = 5058 := ⟨rfl, rfl⟩

/-- Exodus 9:30 (Pym 39, 2256). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tet, .Resh, .MemFinal],
    [.Tav, .Yod, .Resh, .Alef, .Vav, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 39 ∧ verseTotal .Hebrew v0_239 = 2256 := ⟨rfl, rfl⟩

/-- Exodus 9:31 (Pym 37, 3383). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Shin, .Tav, .He],
    [.Vav, .He, .Shin, .Ayin, .Resh, .He],
    [.Nun, .Kaf, .Tav, .He],
    [.Kaf, .Yod],
    [.He, .Shin, .Ayin, .Resh, .He],
    [.Alef, .Bet, .Yod, .Bet],
    [.Vav, .He, .Pe, .Shin, .Tav, .He],
    [.Gimel, .Bet, .Ayin, .Lamed]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 37 ∧ verseTotal .Hebrew v0_240 = 3383 := ⟨rfl, rfl⟩

/-- Exodus 9:32 (Pym 26, 1282). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Tet, .He],
    [.Vav, .He, .Kaf, .Samekh, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Nun, .Kaf, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Pe, .Yod, .Lamed, .Tav],
    [.He, .Nun, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 26 ∧ verseTotal .Hebrew v0_241 = 1282 := ⟨rfl, rfl⟩

/-- Exodus 9:33 (Pym 64, 4286). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .He],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Pe, .Resh, .Shin],
    [.Kaf, .Pe, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Het, .Dalet, .Lamed, .Vav],
    [.He, .Qof, .Lamed, .Vav, .Tav],
    [.Vav, .He, .Bet, .Resh, .Dalet],
    [.Vav, .Mem, .Tet, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Tav, .KafFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 64 ∧ verseTotal .Hebrew v0_242 = 4286 := ⟨rfl, rfl⟩

/-- Exodus 9:34 (Pym 52, 2050). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Het, .Dalet, .Lamed],
    [.He, .Mem, .Tet, .Resh],
    [.Vav, .He, .Bet, .Resh, .Dalet],
    [.Vav, .He, .Qof, .Lamed, .Tav],
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Lamed, .Het, .Tet, .Alef],
    [.Vav, .Yod, .Kaf, .Bet, .Dalet],
    [.Lamed, .Bet, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 52 ∧ verseTotal .Hebrew v0_243 = 2050 := ⟨rfl, rfl⟩

/-- Exodus 9:35 (Pym 44, 3011). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 44 ∧ verseTotal .Hebrew v0_244 = 3011 := ⟨rfl, rfl⟩

/-- Exodus 10:1 (Pym 67, 4607). -/
def v0_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Kaf, .Bet, .Dalet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Bet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Shin, .Tav, .Yod],
    [.Alef, .Tav, .Tav, .Yod],
    [.Alef, .Lamed, .He],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 67 ∧ verseTotal .Hebrew v0_245 = 4607 := ⟨rfl, rfl⟩

/-- Exodus 10:2 (Pym 72, 6595). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Samekh, .Pe, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .NunFinal],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Lamed, .Lamed, .Tav, .Yod],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Tav, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 72 ∧ verseTotal .Hebrew v0_246 = 6595 := ⟨rfl, rfl⟩

/-- Exodus 10:3 (Pym 77, 4342). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Mem, .Alef, .Nun, .Tav],
    [.Lamed, .Ayin, .Nun, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Ayin, .Mem, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Nun, .Yod]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 77 ∧ verseTotal .Hebrew v0_247 = 4342 := ⟨rfl, rfl⟩

/-- Exodus 10:4 (Pym 39, 2138). -/
def v0_248 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Mem, .Alef, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Mem, .Het, .Resh],
    [.Alef, .Resh, .Bet, .He],
    [.Bet, .Gimel, .Bet, .Lamed, .KafFinal]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 39 ∧ verseTotal .Hebrew v0_248 = 2138 := ⟨rfl, rfl⟩

/-- Exodus 10:5 (Pym 83, 6203). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Samekh, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Pe, .Lamed, .Tet, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Resh, .Dalet],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.He, .Tsadi, .Mem, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 83 ∧ verseTotal .Hebrew v0_249 = 6203 := ⟨rfl, rfl⟩

/-- Exodus 10:6 (Pym 94, 5579). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .Vav],
    [.Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Bet, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Bet, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Alef, .Bet, .Vav, .Tav],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Yod, .Vav, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Pe, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 94 ∧ verseTotal .Hebrew v0_250 = 5579 := ⟨rfl, rfl⟩

/-- Exodus 10:7 (Pym 84, 4790). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Zayin, .He],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Mem, .Vav, .Qof, .Shin],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.He, .Tet, .Resh, .MemFinal],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Dalet, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 84 ∧ verseTotal .Hebrew v0_251 = 4790 := ⟨rfl, rfl⟩

/-- Exodus 10:8 (Pym 62, 3339). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Bet],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Alef, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Yod],
    [.Vav, .Mem, .Yod],
    [.He, .He, .Lamed, .Kaf, .Yod, .MemFinal]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 62 ∧ verseTotal .Hebrew v0_252 = 3339 := ⟨rfl, rfl⟩

/-- Exodus 10:9 (Pym 67, 2781). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Bet, .Nun, .Ayin, .Resh, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Zayin, .Qof, .Nun, .Yod, .Nun, .Vav],
    [.Nun, .Lamed, .KafFinal],
    [.Bet, .Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Bet, .Nun, .Vav, .Tav, .Nun, .Vav],
    [.Bet, .Tsadi, .Alef, .Nun, .Nun, .Vav],
    [.Vav, .Bet, .Bet, .Qof, .Resh, .Nun, .Vav],
    [.Nun, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Het, .Gimel],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 67 ∧ verseTotal .Hebrew v0_253 = 2781 := ⟨rfl, rfl⟩

/-- Exodus 10:10 (Pym 57, 3270). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .He, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tet, .Pe, .Kaf, .MemFinal],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .He],
    [.Nun, .Gimel, .Dalet],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 57 ∧ verseTotal .Hebrew v0_254 = 3270 := ⟨rfl, rfl⟩

/-- Exodus 10:11 (Pym 58, 4248). -/
def v0_255 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Lamed, .Kaf, .Vav],
    [.Nun, .Alef],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Resh, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 58 ∧ verseTotal .Hebrew v0_255 = 4248 := ⟨rfl, rfl⟩

/-- Exodus 10:12 (Pym 81, 5490). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Nun, .Tet, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .Bet, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.He, .Bet, .Resh, .Dalet]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 81 ∧ verseTotal .Hebrew v0_256 = 5490 := ⟨rfl, rfl⟩

/-- Exodus 10:13 (Pym 85, 4288). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Mem, .Tet, .He, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .He, .Gimel],
    [.Resh, .Vav, .Het],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .Bet, .Qof, .Resh],
    [.He, .Yod, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.He, .Qof, .Dalet, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Bet, .He]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 85 ∧ verseTotal .Hebrew v0_257 = 4288 := ⟨rfl, rfl⟩

/-- Exodus 10:14 (Pym 77, 2706). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .Bet, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Het],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .NunFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Kaf, .Mem, .He, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .NunFinal]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 77 ∧ verseTotal .Hebrew v0_258 = 2706 := ⟨rfl, rfl⟩

/-- Exodus 10:15 (Pym 98, 8066). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Samekh],
    [.Alef, .Tav],
    [.Ayin, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Het, .Shin, .KafFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tav, .Yod, .Resh],
    [.He, .Bet, .Resh, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Kaf, .Lamed],
    [.Yod, .Resh, .Qof],
    [.Bet, .Ayin, .TsadiFinal],
    [.Vav, .Bet, .Ayin, .Shin, .Bet],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 98 ∧ verseTotal .Hebrew v0_259 = 8066 := ⟨rfl, rfl⟩

/-- Exodus 10:16 (Pym 48, 2557). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 48 ∧ verseTotal .Hebrew v0_260 = 2557 := ⟨rfl, rfl⟩

/-- Exodus 10:17 (Pym 56, 3931). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Alef, .KafFinal],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Vav, .He, .Ayin, .Tav, .Yod, .Resh, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Resh, .Qof],
    [.Alef, .Tav],
    [.He, .Mem, .Vav, .Tav],
    [.He, .Zayin, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 56 ∧ verseTotal .Hebrew v0_261 = 3931 := ⟨rfl, rfl⟩

/-- Exodus 10:18 (Pym 22, 1355). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 22 ∧ verseTotal .Hebrew v0_262 = 1355 := ⟨rfl, rfl⟩

/-- Exodus 10:19 (Pym 69, 3576). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Vav, .Het],
    [.Yod, .MemFinal],
    [.Het, .Zayin, .Qof],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .Bet, .He],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .He, .Vav],
    [.Yod, .Mem, .He],
    [.Samekh, .Vav, .PeFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Het, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 69 ∧ verseTotal .Hebrew v0_263 = 3576 := ⟨rfl, rfl⟩

/-- Exodus 10:20 (Pym 33, 2324). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 33 ∧ verseTotal .Hebrew v0_264 = 2324 := ⟨rfl, rfl⟩

/-- Exodus 10:21 (Pym 51, 3066). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Nun, .Tet, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Shin],
    [.Het, .Shin, .KafFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 51 ∧ verseTotal .Hebrew v0_265 = 3066 := ⟨rfl, rfl⟩

/-- Exodus 10:22 (Pym 48, 3614). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Alef, .Pe, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 48 ∧ verseTotal .Hebrew v0_266 = 3614 := ⟨rfl, rfl⟩

/-- Exodus 10:23 (Pym 62, 5169). -/
def v0_267 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Mem, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Tav, .Het, .Tav, .Yod, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .He],
    [.Alef, .Vav, .Resh],
    [.Bet, .Mem, .Vav, .Shin, .Bet, .Tav, .MemFinal]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 62 ∧ verseTotal .Hebrew v0_267 = 5169 := ⟨rfl, rfl⟩

/-- Exodus 10:24 (Pym 61, 3264). -/
def v0_268 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Tsadi, .Alef, .Nun, .Kaf, .MemFinal],
    [.Vav, .Bet, .Qof, .Resh, .Kaf, .MemFinal],
    [.Yod, .Tsadi, .Gimel],
    [.Gimel, .MemFinal],
    [.Tet, .Pe, .Kaf, .MemFinal],
    [.Yod, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 61 ∧ verseTotal .Hebrew v0_268 = 3264 := ⟨rfl, rfl⟩

/-- Exodus 10:25 (Pym 48, 3152). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Zayin, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 48 ∧ verseTotal .Hebrew v0_269 = 3152 := ⟨rfl, rfl⟩

/-- Exodus 10:26 (Pym 82, 4109). -/
def v0_270 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Mem, .Qof, .Nun, .Nun, .Vav],
    [.Yod, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef, .Resh],
    [.Pe, .Resh, .Samekh, .He],
    [.Kaf, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Nun, .Qof, .Het],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Mem, .He],
    [.Nun, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .Nun, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 82 ∧ verseTotal .Hebrew v0_270 = 4109 := ⟨rfl, rfl⟩

/-- Exodus 10:27 (Pym 28, 1398). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Lamed, .Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 28 ∧ verseTotal .Hebrew v0_271 = 1398 := ⟨rfl, rfl⟩

/-- Exodus 10:28 (Pym 52, 4456). -/
def v0_272 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Samekh, .PeFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Resh, .Alef, .Tav, .KafFinal],
    [.Pe, .Nun, .Yod],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 52 ∧ verseTotal .Hebrew v0_272 = 4456 := ⟨rfl, rfl⟩

/-- Exodus 10:29 (Pym 30, 2297). -/
def v0_273 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Resh, .Alef, .Vav, .Tav],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 30 ∧ verseTotal .Hebrew v0_273 = 2297 := ⟨rfl, rfl⟩

/-- Exodus 11:1 (Pym 80, 4928). -/
def v0_274 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Gimel, .Ayin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Kaf, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Lamed, .He],
    [.Gimel, .Resh, .Shin],
    [.Yod, .Gimel, .Resh, .Shin],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Zayin, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 80 ∧ verseTotal .Hebrew v0_274 = 4928 := ⟨rfl, rfl⟩

/-- Exodus 11:2 (Pym 54, 3562). -/
def v0_275 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Nun, .Alef],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Shin, .He],
    [.Mem, .Alef, .Tav],
    [.Resh, .Ayin, .Vav, .Tav, .He],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 54 ∧ verseTotal .Hebrew v0_275 = 3562 := ⟨rfl, rfl⟩

/-- Exodus 11:3 (Pym 72, 3899). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Het, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Gimel, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 72 ∧ verseTotal .Hebrew v0_276 = 3899 := ⟨rfl, rfl⟩

/-- Exodus 11:4 (Pym 42, 2468). -/
def v0_277 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Het, .Tsadi, .Tav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 42 ∧ verseTotal .Hebrew v0_277 = 2468 := ⟨rfl, rfl⟩

/-- Exodus 11:5 (Pym 70, 4533). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Kaf, .Vav, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Kaf, .Vav, .Resh],
    [.He, .Shin, .Pe, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Het, .Resh],
    [.He, .Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .He, .Mem, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 70 ∧ verseTotal .Hebrew v0_278 = 4533 := ⟨rfl, rfl⟩

/-- Exodus 11:6 (Pym 48, 3177). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Mem, .He, .Vav],
    [.Lamed, .Alef],
    [.Nun, .He, .Yod, .Tav, .He],
    [.Vav, .Kaf, .Mem, .He, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .PeFinal]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 48 ∧ verseTotal .Hebrew v0_279 = 3177 := ⟨rfl, rfl⟩

/-- Exodus 11:7 (Pym 74, 4402). -/
def v0_280 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Het, .Resh, .TsadiFinal],
    [.Kaf, .Lamed, .Bet],
    [.Lamed, .Shin, .Nun, .Vav],
    [.Lamed, .Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Pe, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 74 ∧ verseTotal .Hebrew v0_280 = 4402 := ⟨rfl, rfl⟩

/-- Exodus 11:8 (Pym 78, 4235). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Tsadi, .Alef],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Tsadi, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Het, .Resh, .Yod],
    [.Alef, .PeFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 78 ∧ verseTotal .Hebrew v0_281 = 4235 := ⟨rfl, rfl⟩

/-- Exodus 11:9 (Pym 51, 3573). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Resh, .Bet, .Vav, .Tav],
    [.Mem, .Vav, .Pe, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 51 ∧ verseTotal .Hebrew v0_282 = 3573 := ⟨rfl, rfl⟩

/-- Exodus 11:10 (Pym 72, 5242). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 72 ∧ verseTotal .Hebrew v0_283 = 5242 := ⟨rfl, rfl⟩

/-- Exodus 12:1 (Pym 34, 1896). -/
def v0_284 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Alef, .He, .Resh, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 34 ∧ verseTotal .Hebrew v0_284 = 1896 := ⟨rfl, rfl⟩

/-- Exodus 12:2 (Pym 38, 2658). -/
def v0_285 : VerseOf .Hebrew := [
    [.He, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Resh, .Alef, .Shin],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin, .Yod],
    [.He, .Shin, .Nun, .He]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 38 ∧ verseTotal .Hebrew v0_285 = 2658 := ⟨rfl, rfl⟩

/-- Exodus 12:3 (Pym 57, 4923). -/
def v0_286 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Shin, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .He],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Tav],
    [.Shin, .He],
    [.Lamed, .Bet, .Yod, .Tav]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 57 ∧ verseTotal .Hebrew v0_286 = 4923 := ⟨rfl, rfl⟩

/-- Exodus 12:4 (Pym 68, 5423). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Mem, .Ayin, .Tet],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .He, .Yod, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Kaf, .Nun, .Vav],
    [.He, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Bet, .Mem, .Kaf, .Samekh, .Tav],
    [.Nun, .Pe, .Shin, .Tav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Yod],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Tav, .Kaf, .Samekh, .Vav],
    [.Ayin, .Lamed],
    [.He, .Shin, .He]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 68 ∧ verseTotal .Hebrew v0_287 = 5423 := ⟨rfl, rfl⟩

/-- Exodus 12:5 (Pym 41, 2758). -/
def v0_288 : VerseOf .Hebrew := [
    [.Shin, .He],
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .NunFinal],
    [.Shin, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Kaf, .Bet, .Shin, .Yod, .MemFinal],
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.Tav, .Qof, .Het, .Vav]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 41 ∧ verseTotal .Hebrew v0_288 = 2758 := ⟨rfl, rfl⟩

/-- Exodus 12:6 (Pym 63, 4788). -/
def v0_289 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Resh, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Shin, .Het, .Tet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 63 ∧ verseTotal .Hebrew v0_289 = 4788 := ⟨rfl, rfl⟩

/-- Exodus 12:7 (Pym 56, 4292). -/
def v0_290 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Shin, .Qof, .Vav, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 56 ∧ verseTotal .Hebrew v0_290 = 4292 := ⟨rfl, rfl⟩

/-- Exodus 12:8 (Pym 42, 2700). -/
def v0_291 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Shin, .Resh],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Zayin, .He],
    [.Tsadi, .Lamed, .Yod],
    [.Alef, .Shin],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Mem, .Resh, .Resh, .Yod, .MemFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .He, .Vav]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 42 ∧ verseTotal .Hebrew v0_291 = 2700 := ⟨rfl, rfl⟩

/-- Exodus 12:9 (Pym 52, 3306). -/
def v0_292 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Nun, .Alef],
    [.Vav, .Bet, .Shin, .Lamed],
    [.Mem, .Bet, .Shin, .Lamed],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tsadi, .Lamed, .Yod],
    [.Alef, .Shin],
    [.Resh, .Alef, .Shin, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Resh, .Ayin, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Resh, .Bet, .Vav]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 52 ∧ verseTotal .Hebrew v0_292 = 3306 := ⟨rfl, rfl⟩

/-- Exodus 12:10 (Pym 40, 4033). -/
def v0_293 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Vav, .Tav, .Yod, .Resh, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .He, .Nun, .Tav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Bet, .Alef, .Shin],
    [.Tav, .Shin, .Resh, .Pe, .Vav]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 40 ∧ verseTotal .Hebrew v0_293 = 4033 := ⟨rfl, rfl⟩

/-- Exodus 12:11 (Pym 73, 3846). -/
def v0_294 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Kaf, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Tav, .Nun, .Yod, .Kaf, .MemFinal],
    [.Het, .Gimel, .Resh, .Yod, .MemFinal],
    [.Nun, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Mem, .Qof, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Bet, .Het, .Pe, .Zayin, .Vav, .NunFinal],
    [.Pe, .Samekh, .Het],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 73 ∧ verseTotal .Hebrew v0_294 = 3846 := ⟨rfl, rfl⟩

/-- Exodus 12:12 (Pym 84, 4460). -/
def v0_295 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Zayin, .He],
    [.Vav, .He, .Kaf, .Yod, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Ayin, .Shin, .He],
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 84 ∧ verseTotal .Hebrew v0_295 = 4460 := ⟨rfl, rfl⟩

/-- Exodus 12:13 (Pym 82, 6396). -/
def v0_296 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Dalet, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Pe, .Samekh, .Het, .Tav, .Yod],
    [.Ayin, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Kaf, .MemFinal],
    [.Nun, .Gimel, .PeFinal],
    [.Lamed, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Bet, .He, .Kaf, .Tav, .Yod],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 82 ∧ verseTotal .Hebrew v0_296 = 6396 := ⟨rfl, rfl⟩

/-- Exodus 12:14 (Pym 54, 3218). -/
def v0_297 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Vav, .Het, .Gimel, .Tav, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Tav, .Het, .Gimel, .He, .Vav]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 54 ∧ verseTotal .Hebrew v0_297 = 3218 := ⟨rfl, rfl⟩

/-- Exodus 12:15 (Pym 93, 7789). -/
def v0_298 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Alef, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Tav, .Shin, .Bet, .Yod, .Tav, .Vav],
    [.Shin, .Alef, .Resh],
    [.Mem, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Het, .Mem, .TsadiFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Ayin, .Yod]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 93 ∧ verseTotal .Hebrew v0_298 = 7789 := ⟨rfl, rfl⟩

/-- Exodus 12:16 (Pym 88, 4928). -/
def v0_299 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Mem, .Qof, .Resh, .Alef],
    [.Qof, .Dalet, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Alef, .Kaf, .He],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .He, .MemFinal],
    [.Alef, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 88 ∧ verseTotal .Hebrew v0_299 = 4928 := ⟨rfl, rfl⟩

/-- Exodus 12:17 (Pym 80, 7254). -/
def v0_300 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Vav, .Tsadi, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Het, .Qof, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 80 ∧ verseTotal .Hebrew v0_300 = 7254 := ⟨rfl, rfl⟩

/-- Exodus 12:18 (Pym 56, 4452). -/
def v0_301 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Alef, .Shin, .NunFinal],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Tsadi, .Tav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.He, .Alef, .Het, .Dalet],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Resh, .Bet]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 56 ∧ verseTotal .Hebrew v0_301 = 4452 := ⟨rfl, rfl⟩

/-- Exodus 12:19 (Pym 71, 5641). -/
def v0_302 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Shin, .Alef, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Tsadi, .Tav],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Gimel, .Resh],
    [.Vav, .Bet, .Alef, .Zayin, .Resh, .Het],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 71 ∧ verseTotal .Hebrew v0_302 = 5641 := ⟨rfl, rfl⟩

/-- Exodus 12:20 (Pym 34, 2979). -/
def v0_303 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Het, .Mem, .Tsadi, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Vav, .Shin, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 34 ∧ verseTotal .Hebrew v0_303 = 2979 := ⟨rfl, rfl⟩

/-- Exodus 12:21 (Pym 61, 3910). -/
def v0_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Kaf, .Vav],
    [.Vav, .Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Het, .Tet, .Vav],
    [.He, .Pe, .Samekh, .Het]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 61 ∧ verseTotal .Hebrew v0_304 = 3910 := ⟨rfl, rfl⟩

/-- Exodus 12:22 (Pym 92, 7872). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Alef, .Gimel, .Dalet, .Tav],
    [.Alef, .Zayin, .Vav, .Bet],
    [.Vav, .Tet, .Bet, .Lamed, .Tav, .MemFinal],
    [.Bet, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .PeFinal],
    [.Vav, .He, .Gimel, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Qof, .Vav, .PeFinal],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Mem, .NunFinal],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Qof, .Resh]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 92 ∧ verseTotal .Hebrew v0_305 = 7872 := ⟨rfl, rfl⟩

/-- Exodus 12:23 (Pym 88, 6554). -/
def v0_306 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Gimel, .PeFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Qof, .Vav, .PeFinal],
    [.Vav, .Ayin, .Lamed],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Zayin, .Vav, .Zayin, .Tav],
    [.Vav, .Pe, .Samekh, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Pe, .Tav, .Het],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .NunFinal],
    [.He, .Mem, .Shin, .Het, .Yod, .Tav],
    [.Lamed, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Nun, .Gimel, .PeFinal]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 88 ∧ verseTotal .Hebrew v0_306 = 6554 := ⟨rfl, rfl⟩

/-- Exodus 12:24 (Pym 32, 2141). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Het, .Qof],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 32 ∧ verseTotal .Hebrew v0_307 = 2141 := ⟨rfl, rfl⟩

/-- Exodus 12:25 (Pym 53, 4482). -/
def v0_308 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 53 ∧ verseTotal .Hebrew v0_308 = 4482 := ⟨rfl, rfl⟩

/-- Exodus 12:26 (Pym 35, 1170). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .He],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 35 ∧ verseTotal .Hebrew v0_309 = 1170 := ⟨rfl, rfl⟩

/-- Exodus 12:27 (Pym 83, 5969). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Zayin, .Bet, .Het],
    [.Pe, .Samekh, .Het],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Pe, .Samekh, .Het],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Nun, .Gimel, .Pe, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod, .Nun, .Vav],
    [.He, .Tsadi, .Yod, .Lamed],
    [.Vav, .Yod, .Qof, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 83 ∧ verseTotal .Hebrew v0_310 = 5969 := ⟨rfl, rfl⟩

/-- Exodus 12:28 (Pym 44, 3169). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 44 ∧ verseTotal .Hebrew v0_311 = 3169 := ⟨rfl, rfl⟩

/-- Exodus 12:29 (Pym 86, 4438). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Tsadi, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Kaf, .He],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Kaf, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Kaf, .Vav, .Resh],
    [.He, .Shin, .Bet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .He, .Mem, .He]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 86 ∧ verseTotal .Hebrew v0_312 = 4438 := ⟨rfl, rfl⟩

/-- Exodus 12:30 (Pym 67, 4137). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Tav]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 67 ∧ verseTotal .Hebrew v0_313 = 4137 := ⟨rfl, rfl⟩

/-- Exodus 12:31 (Pym 73, 4138). -/
def v0_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Shin, .He],
    [.Vav, .Lamed, .Alef, .He, .Resh, .NunFinal],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .Mem, .Vav],
    [.Tsadi, .Alef, .Vav],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .Kaf, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 73 ∧ verseTotal .Hebrew v0_314 = 4138 := ⟨rfl, rfl⟩

/-- Exodus 12:32 (Pym 41, 3114). -/
def v0_315 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Tsadi, .Alef, .Nun, .Kaf, .MemFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Qof, .Resh, .Kaf, .MemFinal],
    [.Qof, .Het, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .Yod]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 41 ∧ verseTotal .Hebrew v0_315 = 3114 := ⟨rfl, rfl⟩

/-- Exodus 12:33 (Pym 44, 3058). -/
def v0_316 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Het, .Zayin, .Qof],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .He, .Resh],
    [.Lamed, .Shin, .Lamed, .Het, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed, .Nun, .Vav],
    [.Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 44 ∧ verseTotal .Hebrew v0_316 = 3058 := ⟨rfl, rfl⟩

/-- Exodus 12:34 (Pym 42, 4611). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Tsadi, .Qof, .Vav],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Het, .Mem, .TsadiFinal],
    [.Mem, .Shin, .Alef, .Resh, .Tav, .MemFinal],
    [.Tsadi, .Resh, .Resh, .Tav],
    [.Bet, .Shin, .Mem, .Lamed, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .MemFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 42 ∧ verseTotal .Hebrew v0_317 = 4611 := ⟨rfl, rfl⟩

/-- Exodus 12:35 (Pym 49, 3405). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Shin, .Mem, .Lamed, .Tav]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 49 ∧ verseTotal .Hebrew v0_318 = 3405 := ⟨rfl, rfl⟩

/-- Exodus 12:36 (Pym 45, 2994). -/
def v0_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Het, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Nun, .Tsadi, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 45 ∧ verseTotal .Hebrew v0_319 = 2994 := ⟨rfl, rfl⟩

/-- Exodus 12:37 (Pym 49, 3556). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Resh, .Ayin, .Mem, .Samekh, .Samekh],
    [.Samekh, .Kaf, .Tav, .He],
    [.Kaf, .Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Tet, .PeFinal]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 49 ∧ verseTotal .Hebrew v0_320 = 3556 := ⟨rfl, rfl⟩

/-- Exodus 12:38 (Pym 32, 1790). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Resh, .Bet],
    [.Resh, .Bet],
    [.Ayin, .Lamed, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Mem, .Qof, .Nun, .He],
    [.Kaf, .Bet, .Dalet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 32 ∧ verseTotal .Hebrew v0_321 = 1790 := ⟨rfl, rfl⟩

/-- Exodus 12:39 (Pym 80, 5165). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Tsadi, .Qof],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Gimel, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Het, .Mem, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .Resh, .Shin, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .He, .Tav, .Mem, .He, .Mem, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Tsadi, .Dalet, .He],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 80 ∧ verseTotal .Hebrew v0_322 = 5165 := ⟨rfl, rfl⟩

/-- Exodus 12:40 (Pym 46, 4274). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Vav, .Shin, .Bet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 46 ∧ verseTotal .Hebrew v0_323 = 4274 := ⟨rfl, rfl⟩

/-- Exodus 12:41 (Pym 66, 4081). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 66 ∧ verseTotal .Hebrew v0_324 = 4081 := ⟨rfl, rfl⟩

/-- Exodus 12:42 (Pym 69, 3733). -/
def v0_325 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Lamed],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .Zayin, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 69 ∧ verseTotal .Hebrew v0_325 = 3733 := ⟨rfl, rfl⟩

/-- Exodus 12:43 (Pym 44, 2462). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Zayin, .Alef, .Tav],
    [.Het, .Qof, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 44 ∧ verseTotal .Hebrew v0_326 = 2462 := ⟨rfl, rfl⟩

/-- Exodus 12:44 (Pym 32, 2158). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .Qof, .Nun, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Mem, .Lamed, .Tav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Zayin],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 32 ∧ verseTotal .Hebrew v0_327 = 2158 := ⟨rfl, rfl⟩

/-- Exodus 12:45 (Pym 17, 1344). -/
def v0_328 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Shin, .Bet],
    [.Vav, .Shin, .Kaf, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 17 ∧ verseTotal .Hebrew v0_328 = 1344 := ⟨rfl, rfl⟩

/-- Exodus 12:46 (Pym 47, 3392). -/
def v0_329 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Dalet],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Mem, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Bet, .Shin, .Resh],
    [.Het, .Vav, .Tsadi, .He],
    [.Vav, .Ayin, .Tsadi, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet, .Resh, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 47 ∧ verseTotal .Hebrew v0_329 = 3392 := ⟨rfl, rfl⟩

/-- Exodus 12:47 (Pym 17, 1858). -/
def v0_330 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 17 ∧ verseTotal .Hebrew v0_330 = 1858 := ⟨rfl, rfl⟩

/-- Exodus 12:48 (Pym 74, 4004). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Gimel, .Resh],
    [.Vav, .Ayin, .Shin, .He],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Vav, .Lamed],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Vav, .Alef, .Zayin],
    [.Yod, .Qof, .Resh, .Bet],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Bet, .Vav]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 74 ∧ verseTotal .Hebrew v0_331 = 4004 := ⟨rfl, rfl⟩

/-- Exodus 12:49 (Pym 29, 2231). -/
def v0_332 : VerseOf .Hebrew := [
    [.Tav, .Vav, .Resh, .He],
    [.Alef, .Het, .Tav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Zayin, .Resh, .Het],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.He, .Gimel, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 29 ∧ verseTotal .Hebrew v0_332 = 2231 := ⟨rfl, rfl⟩

/-- Exodus 12:50 (Pym 43, 3548). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Resh, .NunFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 43 ∧ verseTotal .Hebrew v0_333 = 3548 := ⟨rfl, rfl⟩

/-- Exodus 12:51 (Pym 50, 2797). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Bet, .Alef, .Tav, .MemFinal]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 50 ∧ verseTotal .Hebrew v0_334 = 2797 := ⟨rfl, rfl⟩

/-- Exodus 13:1 (Pym 18, 895). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 18 ∧ verseTotal .Hebrew v0_335 = 895 := ⟨rfl, rfl⟩

/-- Exodus 13:2 (Pym 43, 2073). -/
def v0_336 : VerseOf .Hebrew := [
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Pe, .Tet, .Resh],
    [.Kaf, .Lamed],
    [.Resh, .Het, .MemFinal],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .Bet, .He, .Mem, .He],
    [.Lamed, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 43 ∧ verseTotal .Hebrew v0_336 = 2073 := ⟨rfl, rfl⟩

/-- Exodus 13:3 (Pym 83, 4548). -/
def v0_337 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Zayin, .Qof],
    [.Yod, .Dalet],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Het, .Mem, .TsadiFinal]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 83 ∧ verseTotal .Hebrew v0_337 = 4548 := ⟨rfl, rfl⟩

/-- Exodus 13:4 (Pym 21, 987). -/
def v0_338 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 21 ∧ verseTotal .Hebrew v0_338 = 987 := ⟨rfl, rfl⟩

/-- Exodus 13:5 (Pym 103, 6508). -/
def v0_339 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Dalet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Zayin, .He]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 103 ∧ verseTotal .Hebrew v0_339 = 6508 := ⟨rfl, rfl⟩

/-- Exodus 13:6 (Pym 33, 2381). -/
def v0_340 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Tav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 33 ∧ verseTotal .Hebrew v0_340 = 2381 := ⟨rfl, rfl⟩

/-- Exodus 13:7 (Pym 50, 3227). -/
def v0_341 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Het, .Mem, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Alef, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Lamed, .KafFinal]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 50 ∧ verseTotal .Hebrew v0_341 = 3227 := ⟨rfl, rfl⟩

/-- Exodus 13:8 (Pym 48, 2522). -/
def v0_342 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Dalet, .Tav],
    [.Lamed, .Bet, .Nun, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Zayin, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Bet, .Tsadi, .Alef, .Tav, .Yod],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 48 ∧ verseTotal .Hebrew v0_342 = 2522 := ⟨rfl, rfl⟩

/-- Exodus 13:9 (Pym 74, 3676). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Tav, .Vav, .Resh, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Pe, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.He, .Vav, .Tsadi, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 74 ∧ verseTotal .Hebrew v0_343 = 3676 := ⟨rfl, rfl⟩

/-- Exodus 13:10 (Pym 31, 2278). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet, .He],
    [.Mem, .Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Mem, .He]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 31 ∧ verseTotal .Hebrew v0_344 = 2278 := ⟨rfl, rfl⟩

/-- Exodus 13:11 (Pym 49, 2665). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 49 ∧ verseTotal .Hebrew v0_345 = 2665 := ⟨rfl, rfl⟩

/-- Exodus 13:12 (Pym 52, 3145). -/
def v0_346 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Shin, .Gimel, .Resh],
    [.Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 52 ∧ verseTotal .Hebrew v0_346 = 3145 := ⟨rfl, rfl⟩

/-- Exodus 13:13 (Pym 50, 3620). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Het, .Mem, .Resh],
    [.Tav, .Pe, .Dalet, .He],
    [.Bet, .Shin, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Dalet, .He],
    [.Vav, .Ayin, .Resh, .Pe, .Tav, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Bet, .Bet, .Nun, .Yod, .KafFinal],
    [.Tav, .Pe, .Dalet, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 50 ∧ verseTotal .Hebrew v0_347 = 3620 := ⟨rfl, rfl⟩

/-- Exodus 13:14 (Pym 67, 3478). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .KafFinal],
    [.Bet, .Nun, .KafFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Het, .Zayin, .Qof],
    [.Yod, .Dalet],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 67 ∧ verseTotal .Hebrew v0_348 = 3478 := ⟨rfl, rfl⟩

/-- Exodus 13:15 (Pym 105, 4727). -/
def v0_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Qof, .Shin, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Vav, .Yod, .He, .Resh, .Gimel],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Kaf, .Resh],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .He, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Yod],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Pe, .Tet, .Resh],
    [.Resh, .Het, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Bet, .Nun, .Yod],
    [.Alef, .Pe, .Dalet, .He]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 105 ∧ verseTotal .Hebrew v0_349 = 4727 := ⟨rfl, rfl⟩

/-- Exodus 13:16 (Pym 54, 2139). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Kaf, .He],
    [.Vav, .Lamed, .Tet, .Vav, .Tet, .Pe, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Zayin, .Qof],
    [.Yod, .Dalet],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 54 ∧ verseTotal .Hebrew v0_350 = 2139 := ⟨rfl, rfl⟩

/-- Exodus 13:17 (Pym 88, 5363). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Lamed, .Het],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Vav, .Bet],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Nun, .Het, .MemFinal],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Resh, .Alef, .Tav, .MemFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Shin, .Bet, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 88 ∧ verseTotal .Hebrew v0_351 = 5363 := ⟨rfl, rfl⟩

/-- Exodus 13:18 (Pym 53, 3175). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Vav, .Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 53 ∧ verseTotal .Hebrew v0_352 = 3175 := ⟨rfl, rfl⟩

/-- Exodus 13:19 (Pym 83, 6827). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.He, .Shin, .Bet, .Ayin],
    [.He, .Shin, .Bet, .Yod, .Ayin],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Qof, .Dalet],
    [.Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Mem, .Tav, .Yod],
    [.Mem, .Zayin, .He],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 83 ∧ verseTotal .Hebrew v0_353 = 6827 := ⟨rfl, rfl⟩

/-- Exodus 13:20 (Pym 27, 1643). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .Samekh, .Kaf, .Tav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 27 ∧ verseTotal .Hebrew v0_354 = 1643 := ⟨rfl, rfl⟩

/-- Exodus 13:21 (Pym 68, 2929). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Ayin, .Nun, .NunFinal],
    [.Lamed, .Nun, .Het, .Tav, .MemFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Alef, .Shin],
    [.Lamed, .He, .Alef, .Yod, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 68 ∧ verseTotal .Hebrew v0_355 = 2929 := ⟨rfl, rfl⟩

/-- Exodus 13:22 (Pym 37, 1574). -/
def v0_356 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Mem, .Yod, .Shin],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Ayin, .Mem, .Vav, .Dalet],
    [.He, .Alef, .Shin],
    [.Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 37 ∧ verseTotal .Hebrew v0_356 = 1574 := ⟨rfl, rfl⟩

/-- Exodus 14:1 (Pym 18, 895). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 18 ∧ verseTotal .Hebrew v0_357 = 895 := ⟨rfl, rfl⟩

/-- Exodus 14:2 (Pym 71, 3584). -/
def v0_358 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Pe, .Yod],
    [.He, .Het, .Yod, .Resh, .Tav],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Gimel, .Dalet, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Tsadi, .Pe, .NunFinal],
    [.Nun, .Kaf, .Het, .Vav],
    [.Tav, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 71 ∧ verseTotal .Hebrew v0_358 = 3584 := ⟨rfl, rfl⟩

/-- Exodus 14:3 (Pym 41, 2364). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Pe, .Resh, .Ayin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Bet, .Kaf, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Samekh, .Gimel, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 41 ∧ verseTotal .Hebrew v0_359 = 2364 := ⟨rfl, rfl⟩

/-- Exodus 14:4 (Pym 69, 3435). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Het, .Zayin, .Qof, .Tav, .Yod],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet, .He],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 69 ∧ verseTotal .Hebrew v0_360 = 3435 := ⟨rfl, rfl⟩

/-- Exodus 14:5 (Pym 80, 4322). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Lamed, .Bet, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Bet, .Dalet, .Nun, .Vav]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 80 ∧ verseTotal .Hebrew v0_361 = 4322 := ⟨rfl, rfl⟩

/-- Exodus 14:6 (Pym 23, 1683). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Qof, .Het],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 23 ∧ verseTotal .Hebrew v0_362 = 1683 := ⟨rfl, rfl⟩

/-- Exodus 14:7 (Pym 38, 3099). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Shin, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Resh, .Kaf, .Bet],
    [.Bet, .Het, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Kaf, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed, .Vav]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 38 ∧ verseTotal .Hebrew v0_363 = 3099 := ⟨rfl, rfl⟩

/-- Exodus 14:8 (Pym 62, 3558). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Zayin, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Mem, .He]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 62 ∧ verseTotal .Hebrew v0_364 = 3558 := ⟨rfl, rfl⟩

/-- Exodus 14:9 (Pym 78, 4715). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Yod, .Gimel, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Het, .Nun, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Resh, .Kaf, .Bet],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Vav, .Het, .Yod, .Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Het, .Yod, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Lamed],
    [.Tsadi, .Pe, .NunFinal]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 78 ∧ verseTotal .Hebrew v0_365 = 4715 := ⟨rfl, rfl⟩

/-- Exodus 14:10 (Pym 78, 4300). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Resh, .Ayin, .He],
    [.He, .Qof, .Resh, .Yod, .Bet],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Samekh, .Ayin],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 78 ∧ verseTotal .Hebrew v0_366 = 4300 := ⟨rfl, rfl⟩

/-- Exodus 14:11 (Pym 71, 4776). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.He, .Mem, .Bet, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .He, .Vav, .Tsadi, .Yod, .Alef, .Nun, .Vav],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 71 ∧ verseTotal .Hebrew v0_367 = 4776 := ⟨rfl, rfl⟩

/-- Exodus 14:12 (Pym 79, 4606). -/
def v0_368 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Dalet, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Bet, .Dalet, .He],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Mem, .Tav, .Nun, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 79 ∧ verseTotal .Hebrew v0_368 = 4606 := ⟨rfl, rfl⟩

/-- Exodus 14:13 (Pym 97, 7954). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Vav, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Yod, .Shin, .Vav, .Ayin, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .Pe, .Vav],
    [.Lamed, .Resh, .Alef, .Tav, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 97 ∧ verseTotal .Hebrew v0_369 = 7954 := ⟨rfl, rfl⟩

/-- Exodus 14:14 (Pym 22, 1625). -/
def v0_370 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Yod, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Het, .Resh, .Yod, .Shin, .Vav, .NunFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 22 ∧ verseTotal .Hebrew v0_370 = 1625 := ⟨rfl, rfl⟩

/-- Exodus 14:15 (Pym 41, 2397). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Mem, .He],
    [.Tav, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Samekh, .Ayin, .Vav]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 41 ∧ verseTotal .Hebrew v0_371 = 2397 := ⟨rfl, rfl⟩

/-- Exodus 14:16 (Pym 57, 3406). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.He, .Resh, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Tet, .KafFinal],
    [.Vav, .Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Bet, .Qof, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Bet, .Yod, .Bet, .Shin, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 57 ∧ verseTotal .Hebrew v0_372 = 3406 := ⟨rfl, rfl⟩

/-- Exodus 14:17 (Pym 63, 2780). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Kaf, .Bet, .Dalet, .He],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Bet, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 63 ∧ verseTotal .Hebrew v0_373 = 2780 := ⟨rfl, rfl⟩

/-- Exodus 14:18 (Pym 42, 1827). -/
def v0_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Kaf, .Bet, .Dalet, .Yod],
    [.Bet, .Pe, .Resh, .Ayin, .He],
    [.Bet, .Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Bet, .Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 42 ∧ verseTotal .Hebrew v0_374 = 1827 := ⟨rfl, rfl⟩

/-- Exodus 14:19 (Pym 72, 2672). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Ayin, .Mem, .Vav, .Dalet],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 72 ∧ verseTotal .Hebrew v0_375 = 2672 := ⟨rfl, rfl⟩

/-- Exodus 14:20 (Pym 72, 3043). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .NunFinal],
    [.Mem, .Het, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .He, .Het, .Shin, .KafFinal],
    [.Vav, .Yod, .Alef, .Resh],
    [.Alef, .Tav],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Resh, .Bet],
    [.Zayin, .He],
    [.Alef, .Lamed],
    [.Zayin, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 72 ∧ verseTotal .Hebrew v0_376 = 3043 := ⟨rfl, rfl⟩

/-- Exodus 14:21 (Pym 72, 3428). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Bet, .Resh, .Vav, .Het],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Zayin, .He],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Vav, .Yod, .Bet, .Qof, .Ayin, .Vav],
    [.He, .Mem, .Yod, .MemFinal]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 72 ∧ verseTotal .Hebrew v0_377 = 3428 := ⟨rfl, rfl⟩

/-- Exodus 14:22 (Pym 49, 2306). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Het, .Mem, .He],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .MemFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 49 ∧ verseTotal .Hebrew v0_378 = 2306 := ⟨rfl, rfl⟩

/-- Exodus 14:23 (Pym 49, 2848). -/
def v0_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.Samekh, .Vav, .Samekh],
    [.Pe, .Resh, .Ayin, .He],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Pe, .Resh, .Shin, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 49 ∧ verseTotal .Hebrew v0_379 = 2848 := ⟨rfl, rfl⟩

/-- Exodus 14:24 (Pym 60, 3861). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Alef, .Shin, .Mem, .Resh, .Tav],
    [.He, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Qof, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Het, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Mem, .Vav, .Dalet],
    [.Alef, .Shin],
    [.Vav, .Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 60 ∧ verseTotal .Hebrew v0_380 = 3861 := ⟨rfl, rfl⟩

/-- Exodus 14:25 (Pym 71, 4120). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Resh],
    [.Alef, .Tav],
    [.Alef, .Pe, .NunFinal],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Nun, .He, .Gimel, .He, .Vav],
    [.Bet, .Kaf, .Bet, .Dalet, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Vav, .Samekh, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 71 ∧ verseTotal .Hebrew v0_381 = 4120 := ⟨rfl, rfl⟩

/-- Exodus 14:26 (Pym 57, 3242). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Kaf, .Bet, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Resh, .Shin, .Yod, .Vav]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 57 ∧ verseTotal .Hebrew v0_382 = 3242 := ⟨rfl, rfl⟩

/-- Exodus 14:27 (Pym 76, 5593). -/
def v0_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.Bet, .Qof, .Resh],
    [.Lamed, .Alef, .Yod, .Tav, .Nun, .Vav],
    [.Vav, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Vav],
    [.Vav, .Yod, .Nun, .Ayin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 76 ∧ verseTotal .Hebrew v0_383 = 5593 := ⟨rfl, rfl⟩

/-- Exodus 14:28 (Pym 67, 3764). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Samekh, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Bet, .He, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 67 ∧ verseTotal .Hebrew v0_384 = 3764 := ⟨rfl, rfl⟩

/-- Exodus 14:29 (Pym 49, 2348). -/
def v0_385 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .MemFinal],
    [.Vav, .He, .Mem, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Het, .Mem, .He],
    [.Mem, .Yod, .Mem, .Yod, .Nun, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Alef, .Lamed, .MemFinal]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 49 ∧ verseTotal .Hebrew v0_385 = 2348 := ⟨rfl, rfl⟩

/-- Exodus 14:30 (Pym 58, 4783). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 58 ∧ verseTotal .Hebrew v0_386 = 4783 := ⟨rfl, rfl⟩

/-- Exodus 14:31 (Pym 71, 3870). -/
def v0_387 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Yod, .Dalet],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 71 ∧ verseTotal .Hebrew v0_387 = 3870 := ⟨rfl, rfl⟩

/-- Exodus 15:1 (Pym 76, 4683). -/
def v0_388 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Shin, .Yod, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Shin, .Yod, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Yod, .Resh, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Gimel, .Alef, .He],
    [.Gimel, .Alef, .He],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet, .Vav],
    [.Resh, .Mem, .He],
    [.Bet, .Yod, .MemFinal]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 76 ∧ verseTotal .Hebrew v0_388 = 4683 := ⟨rfl, rfl⟩

/-- Exodus 15:2 (Pym 48, 1781). -/
def v0_389 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Yod],
    [.Vav, .Zayin, .Mem, .Resh, .Tav],
    [.Yod, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Zayin, .He],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Nun, .Vav, .He, .Vav],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Resh, .Mem, .Mem, .Nun, .He, .Vav]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 48 ∧ verseTotal .Hebrew v0_389 = 1781 := ⟨rfl, rfl⟩

/-- Exodus 15:3 (Pym 19, 832). -/
def v0_390 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 19 ∧ verseTotal .Hebrew v0_390 = 832 := ⟨rfl, rfl⟩

/-- Exodus 15:4 (Pym 40, 2531). -/
def v0_391 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Kaf, .Bet, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Het, .Yod, .Lamed, .Vav],
    [.Yod, .Resh, .He],
    [.Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Het, .Resh],
    [.Shin, .Lamed, .Shin, .Yod, .Vav],
    [.Tet, .Bet, .Ayin, .Vav],
    [.Bet, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 40 ∧ verseTotal .Hebrew v0_391 = 2531 := ⟨rfl, rfl⟩

/-- Exodus 15:5 (Pym 26, 1898). -/
def v0_392 : VerseOf .Hebrew := [
    [.Tav, .He, .Mem, .Tav],
    [.Yod, .Kaf, .Samekh, .Yod, .Mem, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Bet, .Mem, .Tsadi, .Vav, .Lamed, .Tav],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Bet, .NunFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 26 ∧ verseTotal .Hebrew v0_392 = 1898 := ⟨rfl, rfl⟩

/-- Exodus 15:6 (Pym 34, 1386). -/
def v0_393 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Alef, .Dalet, .Resh, .Yod],
    [.Bet, .Kaf, .Het],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Resh, .Ayin, .TsadiFinal],
    [.Alef, .Vav, .Yod, .Bet]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 34 ∧ verseTotal .Hebrew v0_393 = 1386 := ⟨rfl, rfl⟩

/-- Exodus 15:7 (Pym 34, 2668). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Bet],
    [.Gimel, .Alef, .Vav, .Nun, .KafFinal],
    [.Tav, .He, .Resh, .Samekh],
    [.Qof, .Mem, .Yod, .KafFinal],
    [.Tav, .Shin, .Lamed, .Het],
    [.Het, .Resh, .Nun, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed, .Mem, .Vav],
    [.Kaf, .Qof, .Shin]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 34 ∧ verseTotal .Hebrew v0_394 = 2668 := ⟨rfl, rfl⟩

/-- Exodus 15:8 (Pym 44, 2310). -/
def v0_395 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Vav, .Het],
    [.Alef, .Pe, .Yod, .KafFinal],
    [.Nun, .Ayin, .Resh, .Mem, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Dalet],
    [.Nun, .Zayin, .Lamed, .Yod, .MemFinal],
    [.Qof, .Pe, .Alef, .Vav],
    [.Tav, .He, .Mem, .Tav],
    [.Bet, .Lamed, .Bet],
    [.Yod, .MemFinal]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 44 ∧ verseTotal .Hebrew v0_395 = 2310 := ⟨rfl, rfl⟩

/-- Exodus 15:9 (Pym 50, 3832). -/
def v0_396 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Vav, .Yod, .Bet],
    [.Alef, .Resh, .Dalet, .PeFinal],
    [.Alef, .Shin, .Yod, .Gimel],
    [.Alef, .Het, .Lamed, .Qof],
    [.Shin, .Lamed, .Lamed],
    [.Tav, .Mem, .Lamed, .Alef, .Mem, .Vav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Resh, .Yod, .Qof],
    [.Het, .Resh, .Bet, .Yod],
    [.Tav, .Vav, .Resh, .Yod, .Shin, .Mem, .Vav],
    [.Yod, .Dalet, .Yod]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 50 ∧ verseTotal .Hebrew v0_396 = 3832 := ⟨rfl, rfl⟩

/-- Exodus 15:10 (Pym 35, 2531). -/
def v0_397 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Pe, .Tav],
    [.Bet, .Resh, .Vav, .Het, .KafFinal],
    [.Kaf, .Samekh, .Mem, .Vav],
    [.Yod, .MemFinal],
    [.Tsadi, .Lamed, .Lamed, .Vav],
    [.Kaf, .Ayin, .Vav, .Pe, .Resh, .Tav],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Alef, .Dalet, .Yod, .Resh, .Yod, .MemFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 35 ∧ verseTotal .Hebrew v0_397 = 2531 := ⟨rfl, rfl⟩

/-- Exodus 15:11 (Pym 42, 2608). -/
def v0_398 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Kaf, .Mem, .Kaf, .He],
    [.Bet, .Alef, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Kaf, .He],
    [.Nun, .Alef, .Dalet, .Resh],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Nun, .Vav, .Resh, .Alef],
    [.Tav, .He, .Lamed, .Tav],
    [.Ayin, .Shin, .He],
    [.Pe, .Lamed, .Alef]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 42 ∧ verseTotal .Hebrew v0_398 = 2608 := ⟨rfl, rfl⟩

/-- Exodus 15:12 (Pym 18, 1438). -/
def v0_399 : VerseOf .Hebrew := [
    [.Nun, .Tet, .Yod, .Tav],
    [.Yod, .Mem, .Yod, .Nun, .KafFinal],
    [.Tav, .Bet, .Lamed, .Ayin, .Mem, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 18 ∧ verseTotal .Hebrew v0_399 = 1438 := ⟨rfl, rfl⟩
