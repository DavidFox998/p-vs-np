/-!
# The Tapestry — Tanakh 05-Deut, part 2 of 3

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


/-- Deuteronomy 14:3 (Pym 13, 1015). -/
def v1_0 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .He]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 13 ∧ verseTotal .Hebrew v1_0 = 1015 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:4 (Pym 33, 3044). -/
def v1_1 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Bet, .He, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .Vav, .Resh],
    [.Shin, .He],
    [.Kaf, .Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .He],
    [.Ayin, .Zayin, .Yod, .MemFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 33 ∧ verseTotal .Hebrew v1_1 = 3044 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:5 (Pym 30, 1568). -/
def v1_2 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Lamed],
    [.Vav, .Tsadi, .Bet, .Yod],
    [.Vav, .Yod, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Qof, .Vav],
    [.Vav, .Dalet, .Yod, .Shin, .NunFinal],
    [.Vav, .Tav, .Alef, .Vav],
    [.Vav, .Zayin, .Mem, .Resh]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 30 ∧ verseTotal .Hebrew v1_2 = 1568 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:6 (Pym 52, 5620). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Mem, .Pe, .Resh, .Samekh, .Tav],
    [.Pe, .Resh, .Samekh, .He],
    [.Vav, .Shin, .Samekh, .Ayin, .Tav],
    [.Shin, .Samekh, .Ayin],
    [.Shin, .Tav, .Yod],
    [.Pe, .Resh, .Samekh, .Vav, .Tav],
    [.Mem, .Ayin, .Lamed, .Tav],
    [.Gimel, .Resh, .He],
    [.Bet, .Bet, .He, .Mem, .He],
    [.Alef, .Tav, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 52 ∧ verseTotal .Hebrew v1_3 = 5620 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:7 (Pym 98, 6364). -/
def v1_4 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed, .Yod],
    [.He, .Gimel, .Resh, .He],
    [.Vav, .Mem, .Mem, .Pe, .Resh, .Yod, .Samekh, .Yod],
    [.He, .Pe, .Resh, .Samekh, .He],
    [.He, .Shin, .Samekh, .Vav, .Ayin, .He],
    [.Alef, .Tav],
    [.He, .Gimel, .Mem, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .Nun, .Bet, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Pe, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Gimel, .Resh, .He],
    [.He, .Mem, .He],
    [.Vav, .Pe, .Resh, .Samekh, .He],
    [.Lamed, .Alef],
    [.He, .Pe, .Resh, .Yod, .Samekh, .Vav],
    [.Tet, .Mem, .Alef, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 98 ∧ verseTotal .Hebrew v1_4 = 6364 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:8 (Pym 62, 3921). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Zayin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Mem, .Pe, .Resh, .Yod, .Samekh],
    [.Pe, .Resh, .Samekh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Gimel, .Resh, .He],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Bet, .Shin, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Bet, .Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Ayin, .Vav]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 62 ∧ verseTotal .Hebrew v1_5 = 3921 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:9 (Pym 42, 4203). -/
def v1_6 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Zayin, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Samekh, .Nun, .Pe, .Yod, .Resh],
    [.Vav, .Qof, .Shin, .Qof, .Shin, .Tav],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 42 ∧ verseTotal .Hebrew v1_6 = 4203 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:10 (Pym 38, 2900). -/
def v1_7 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Samekh, .Nun, .Pe, .Yod, .Resh],
    [.Vav, .Qof, .Shin, .Qof, .Shin, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 38 ∧ verseTotal .Hebrew v1_7 = 2900 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:11 (Pym 15, 1102). -/
def v1_8 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Tet, .He, .Resh, .He],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 15 ∧ verseTotal .Hebrew v1_8 = 1102 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:12 (Pym 32, 2151). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .He, .MemFinal],
    [.He, .Nun, .Shin, .Resh],
    [.Vav, .He, .Pe, .Resh, .Samekh],
    [.Vav, .He, .Ayin, .Zayin, .Nun, .Yod, .He]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 32 ∧ verseTotal .Hebrew v1_9 = 2151 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:13 (Pym 22, 810). -/
def v1_10 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Alef, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .He],
    [.Vav, .He, .Dalet, .Yod, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 22 ∧ verseTotal .Hebrew v1_10 = 810 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:14 (Pym 13, 865). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Mem, .Yod, .Nun, .Vav]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 13 ∧ verseTotal .Hebrew v1_11 = 865 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:15 (Pym 37, 3362). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav],
    [.He, .Yod, .Ayin, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Tav, .Het, .Mem, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Het, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .TsadiFinal],
    [.Lamed, .Mem, .Yod, .Nun, .He, .Vav]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 37 ∧ verseTotal .Hebrew v1_12 = 3362 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:16 (Pym 22, 2551). -/
def v1_13 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Nun, .Shin, .Vav, .PeFinal],
    [.Vav, .He, .Tav, .Nun, .Shin, .Mem, .Tav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 22 ∧ verseTotal .Hebrew v1_13 = 2551 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:17 (Pym 20, 1939). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Het, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Lamed, .KafFinal]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 20 ∧ verseTotal .Hebrew v1_14 = 1939 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:18 (Pym 32, 1111). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Samekh, .Yod, .Dalet, .He],
    [.Vav, .He, .Alef, .Nun, .Pe, .He],
    [.Lamed, .Mem, .Yod, .Nun, .He],
    [.Vav, .He, .Dalet, .Vav, .Kaf, .Yod, .Pe, .Tav],
    [.Vav, .He, .Ayin, .Tet, .Lamed, .PeFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 32 ∧ verseTotal .Hebrew v1_15 = 1111 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:19 (Pym 26, 1057). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .TsadiFinal],
    [.He, .Ayin, .Vav, .PeFinal],
    [.Tet, .Mem, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 26 ∧ verseTotal .Hebrew v1_16 = 1057 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:20 (Pym 14, 883). -/
def v1_17 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 14 ∧ verseTotal .Hebrew v1_17 = 883 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:21 (Pym 82, 5452). -/
def v1_18 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Bet, .Lamed, .He],
    [.Lamed, .Gimel, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Tav, .Tav, .Nun, .Nun, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Alef, .Vav],
    [.Mem, .Kaf, .Resh],
    [.Lamed, .Nun, .Kaf, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Alef, .Tav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Shin, .Lamed],
    [.Gimel, .Dalet, .Yod],
    [.Bet, .Het, .Lamed, .Bet],
    [.Alef, .Mem, .Vav]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 82 ∧ verseTotal .Hebrew v1_18 = 5452 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:22 (Pym 34, 4227). -/
def v1_19 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Yod, .Tsadi, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Shin, .Nun, .He],
    [.Shin, .Nun, .He]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 34 ∧ verseTotal .Hebrew v1_19 = 4227 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:23 (Pym 103, 7337). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Tav, .Yod, .Resh, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh, .KafFinal],
    [.Vav, .Bet, .Kaf, .Resh, .Tav],
    [.Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Lamed, .Mem, .Dalet],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 103 ∧ verseTotal .Hebrew v1_20 = 7337 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:24 (Pym 81, 4694). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Resh, .Bet, .He],
    [.Mem, .Mem, .KafFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Shin, .Alef, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Het, .Qof],
    [.Mem, .Mem, .KafFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 81 ∧ verseTotal .Hebrew v1_21 = 4694 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:25 (Pym 51, 3424). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Tsadi, .Resh, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Vav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 51 ∧ verseTotal .Hebrew v1_22 = 3424 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:26 (Pym 91, 7917). -/
def v1_23 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Vav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Bet, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Yod, .Yod, .NunFinal],
    [.Vav, .Bet, .Shin, .Kaf, .Resh],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Alef, .Lamed, .KafFinal],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 91 ∧ verseTotal .Hebrew v1_23 = 7917 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:27 (Pym 40, 2220). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Zayin, .Bet, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 40 ∧ verseTotal .Hebrew v1_24 = 2220 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:28 (Pym 49, 5107). -/
def v1_25 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Lamed, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .KafFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .He, .Nun, .Het, .Tav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 49 ∧ verseTotal .Hebrew v1_25 = 5107 := ⟨rfl, rfl⟩

/-- Deuteronomy 14:29 (Pym 96, 5233). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef],
    [.He, .Lamed, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Gimel, .Resh],
    [.Vav, .He, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .He, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 96 ∧ verseTotal .Hebrew v1_26 = 5233 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:1 (Pym 18, 2131). -/
def v1_27 : VerseOf .Hebrew := [
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Shin, .Mem, .Tet, .He]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 18 ∧ verseTotal .Hebrew v1_27 = 2131 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:2 (Pym 69, 4753). -/
def v1_28 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Dalet, .Bet, .Resh],
    [.He, .Shin, .Mem, .Tet, .He],
    [.Shin, .Mem, .Vav, .Tet],
    [.Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Shin, .He],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .He],
    [.Bet, .Resh, .Ayin, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Shin],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Tet, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 69 ∧ verseTotal .Hebrew v1_28 = 4753 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:3 (Pym 33, 3199). -/
def v1_29 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Nun, .Kaf, .Resh, .Yod],
    [.Tav, .Gimel, .Shin],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Tav, .Shin, .Mem, .Tet],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 33 ∧ verseTotal .Hebrew v1_29 = 3199 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:4 (Pym 62, 3317). -/
def v1_30 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Samekh],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .Resh, .KafFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 62 ∧ verseTotal .Hebrew v1_30 = 3317 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:5 (Pym 62, 4982). -/
def v1_31 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 62 ∧ verseTotal .Hebrew v1_31 = 4982 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:6 (Pym 72, 4402). -/
def v1_32 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Resh, .Kaf, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Ayin, .Bet, .Tet, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Tet],
    [.Vav, .Mem, .Shin, .Lamed, .Tav],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Bet, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Shin, .Lamed, .Vav]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 72 ∧ verseTotal .Hebrew v1_32 = 4402 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:7 (Pym 87, 4626). -/
def v1_33 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Alef, .Het, .Dalet],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Mem, .TsadiFinal],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Pe, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Mem, .Alef, .Het, .Yod, .KafFinal],
    [.He, .Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 87 ∧ verseTotal .Hebrew v1_33 = 4626 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:8 (Pym 44, 3659). -/
def v1_34 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Tav, .Het],
    [.Tav, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Vav],
    [.Vav, .He, .Ayin, .Bet, .Tet],
    [.Tav, .Ayin, .Bet, .Yod, .Tet, .Nun, .Vav],
    [.Dalet, .Yod],
    [.Mem, .Het, .Samekh, .Resh, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Samekh, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 44 ∧ verseTotal .Hebrew v1_34 = 3659 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:9 (Pym 99, 6110). -/
def v1_35 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Yod, .He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Bet, .Lamed, .Yod, .Ayin, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Resh, .Bet, .He],
    [.Shin, .Nun, .Tav],
    [.He, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Tav],
    [.He, .Shin, .Mem, .Tet, .He],
    [.Vav, .Resh, .Ayin, .He],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Bet, .Alef, .Het, .Yod, .KafFinal],
    [.He, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Het, .Tet, .Alef]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 99 ∧ verseTotal .Hebrew v1_35 = 6110 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:10 (Pym 70, 4240). -/
def v1_36 : VerseOf .Hebrew := [
    [.Nun, .Tav, .Vav, .NunFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Ayin],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Bet, .Tav, .Tav, .KafFinal],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Gimel, .Lamed, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 70 ∧ verseTotal .Hebrew v1_36 = 4240 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:11 (Pym 71, 3990). -/
def v1_37 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Het, .Dalet, .Lamed],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Pe, .Tav, .Het],
    [.Tav, .Pe, .Tav, .Het],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Yod, .Nun, .KafFinal],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 71 ∧ verseTotal .Hebrew v1_37 = 3990 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:12 (Pym 61, 4589). -/
def v1_38 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod, .He],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Tav],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Het, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Mem, .KafFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 61 ∧ verseTotal .Hebrew v1_38 = 4589 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:13 (Pym 29, 2573). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Het, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 29 ∧ verseTotal .Hebrew v1_39 = 2573 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:14 (Pym 50, 3320). -/
def v1_40 : VerseOf .Hebrew := [
    [.He, .Ayin, .Nun, .Yod, .Qof],
    [.Tav, .Ayin, .Nun, .Yod, .Qof],
    [.Lamed, .Vav],
    [.Mem, .Tsadi, .Alef, .Nun, .KafFinal],
    [.Vav, .Mem, .Gimel, .Resh, .Nun, .KafFinal],
    [.Vav, .Mem, .Yod, .Qof, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 50 ∧ verseTotal .Hebrew v1_40 = 3320 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:15 (Pym 62, 3146). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 62 ∧ verseTotal .Hebrew v1_41 = 3146 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:16 (Pym 46, 1771). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Tsadi, .Alef],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Lamed, .Vav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 46 ∧ verseTotal .Hebrew v1_42 = 1771 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:17 (Pym 54, 4440). -/
def v1_43 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Resh, .Tsadi, .Ayin],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Vav],
    [.Vav, .Bet, .Dalet, .Lamed, .Tav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Bet, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .Alef, .PeFinal],
    [.Lamed, .Alef, .Mem, .Tav, .KafFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .NunFinal]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 54 ∧ verseTotal .Hebrew v1_43 = 4440 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:18 (Pym 74, 6172). -/
def v1_44 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Qof, .Shin, .He],
    [.Bet, .Ayin, .Yod, .Nun, .KafFinal],
    [.Bet, .Shin, .Lamed, .Het, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Het, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Nun, .He],
    [.Shin, .Kaf, .Resh],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 74 ∧ verseTotal .Hebrew v1_44 = 6172 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:19 (Pym 72, 4588). -/
def v1_45 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Bet, .Bet, .Qof, .Resh, .KafFinal],
    [.Vav, .Bet, .Tsadi, .Alef, .Nun, .KafFinal],
    [.He, .Zayin, .Kaf, .Resh],
    [.Tav, .Qof, .Dalet, .Yod, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Bet, .Bet, .Kaf, .Resh],
    [.Shin, .Vav, .Resh, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Gimel, .Zayin],
    [.Bet, .Kaf, .Vav, .Resh],
    [.Tsadi, .Alef, .Nun, .KafFinal]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 72 ∧ verseTotal .Hebrew v1_45 = 4588 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:20 (Pym 50, 3260). -/
def v1_46 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.Shin, .Nun, .He],
    [.Bet, .Shin, .Nun, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 50 ∧ verseTotal .Hebrew v1_46 = 3260 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:21 (Pym 45, 1623). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Pe, .Samekh, .Het],
    [.Alef, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Vav, .MemFinal],
    [.Resh, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Bet, .Het, .Nun, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 45 ∧ verseTotal .Hebrew v1_47 = 1623 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:22 (Pym 35, 1612). -/
def v1_48 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Tet, .Mem, .Alef],
    [.Vav, .He, .Tet, .He, .Vav, .Resh],
    [.Yod, .Het, .Dalet, .Vav],
    [.Kaf, .Tsadi, .Bet, .Yod],
    [.Vav, .Kaf, .Alef, .Yod, .Lamed]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 35 ∧ verseTotal .Hebrew v1_48 = 1612 := ⟨rfl, rfl⟩

/-- Deuteronomy 15:23 (Pym 29, 2595). -/
def v1_49 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Alef, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Tav, .Shin, .Pe, .Kaf, .Nun, .Vav],
    [.Kaf, .Mem, .Yod, .MemFinal]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 29 ∧ verseTotal .Hebrew v1_49 = 2595 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:1 (Pym 68, 3418). -/
def v1_50 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Resh],
    [.Alef, .Tav],
    [.Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Alef, .Bet, .Yod, .Bet],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 68 ∧ verseTotal .Hebrew v1_50 = 3418 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:2 (Pym 50, 3163). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Het, .Tav],
    [.Pe, .Samekh, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 50 ∧ verseTotal .Hebrew v1_51 = 3163 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:3 (Pym 95, 6968). -/
def v1_52 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Het, .Mem, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Ayin, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Het, .Pe, .Zayin, .Vav, .NunFinal],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Zayin, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 95 ∧ verseTotal .Hebrew v1_52 = 6968 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:4 (Pym 65, 4661). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Alef, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Yod, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Bet, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Zayin, .Bet, .Het],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Lamed, .Bet, .Qof, .Resh]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 65 ∧ verseTotal .Hebrew v1_53 = 4661 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:5 (Pym 42, 2846). -/
def v1_54 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 42 ∧ verseTotal .Hebrew v1_54 = 2846 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:6 (Pym 72, 5162). -/
def v1_55 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal],
    [.Tav, .Zayin, .Bet, .Het],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Kaf, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Tsadi, .Alef, .Tav, .KafFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 72 ∧ verseTotal .Hebrew v1_55 = 5162 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:7 (Pym 53, 3611). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Lamed, .Tav],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Vav, .Pe, .Nun, .Yod, .Tav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Lamed, .Alef, .He, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 53 ∧ verseTotal .Hebrew v1_56 = 3611 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:8 (Pym 51, 4332). -/
def v1_57 : VerseOf .Hebrew := [
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Ayin, .Tsadi, .Resh, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 51 ∧ verseTotal .Hebrew v1_57 = 4332 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:9 (Pym 42, 4680). -/
def v1_58 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Tav, .Samekh, .Pe, .Resh],
    [.Lamed, .KafFinal],
    [.Mem, .He, .Het, .Lamed],
    [.Het, .Resh, .Mem, .Shin],
    [.Bet, .Qof, .Mem, .He],
    [.Tav, .Het, .Lamed],
    [.Lamed, .Samekh, .Pe, .Resh],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Bet, .Ayin, .Vav, .Tav]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 42 ∧ verseTotal .Hebrew v1_58 = 4680 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:10 (Pym 56, 4903). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Het, .Gimel],
    [.Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Samekh, .Tav],
    [.Nun, .Dalet, .Bet, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 56 ∧ verseTotal .Hebrew v1_59 = 4903 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:11 (Pym 108, 7387). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .He, .Gimel, .Resh],
    [.Vav, .He, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .He, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 108 ∧ verseTotal .Hebrew v1_60 = 7387 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:12 (Pym 41, 3883). -/
def v1_61 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 41 ∧ verseTotal .Hebrew v1_61 = 3883 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:13 (Pym 36, 2847). -/
def v1_62 : VerseOf .Hebrew := [
    [.Het, .Gimel],
    [.He, .Samekh, .Kaf, .Tav],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Samekh, .Pe, .KafFinal],
    [.Mem, .Gimel, .Resh, .Nun, .KafFinal],
    [.Vav, .Mem, .Yod, .Qof, .Bet, .KafFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 36 ∧ verseTotal .Hebrew v1_62 = 2847 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:14 (Pym 61, 4246). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Bet, .Het, .Gimel, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Nun, .KafFinal],
    [.Vav, .Bet, .Tav, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Vav, .He, .Gimel, .Resh],
    [.Vav, .He, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .He, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 61 ∧ verseTotal .Hebrew v1_63 = 4246 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:15 (Pym 84, 4912). -/
def v1_64 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Het, .Gimel],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Alef, .KafFinal],
    [.Shin, .Mem, .Het]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 84 ∧ verseTotal .Hebrew v1_64 = 4912 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:16 (Pym 97, 6330). -/
def v1_65 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .Shin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Bet, .Shin, .Nun, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Vav, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Bet, .Het, .Gimel],
    [.He, .Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Gimel],
    [.He, .Shin, .Bet, .Ayin, .Vav, .Tav],
    [.Vav, .Bet, .Het, .Gimel],
    [.He, .Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Yod, .Qof, .MemFinal]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 97 ∧ verseTotal .Hebrew v1_65 = 6330 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:17 (Pym 33, 3026). -/
def v1_66 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Tav, .Nun, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Kaf, .Bet, .Resh, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 33 ∧ verseTotal .Hebrew v1_66 = 3026 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:18 (Pym 64, 5610). -/
def v1_67 : VerseOf .Hebrew := [
    [.Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .KafFinal],
    [.Vav, .Shin, .Pe, .Tet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 64 ∧ verseTotal .Hebrew v1_67 = 5610 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:19 (Pym 61, 4109). -/
def v1_68 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Tet, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Yod, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Shin, .Het, .Dalet],
    [.Kaf, .Yod],
    [.He, .Shin, .Het, .Dalet],
    [.Yod, .Ayin, .Vav, .Resh],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Lamed, .PeFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Tsadi, .Dalet, .Yod, .Qof, .MemFinal]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 61 ∧ verseTotal .Hebrew v1_68 = 4109 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:20 (Pym 46, 4441). -/
def v1_69 : VerseOf .Hebrew := [
    [.Tsadi, .Dalet, .Qof],
    [.Tsadi, .Dalet, .Qof],
    [.Tav, .Resh, .Dalet, .PeFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .He],
    [.Vav, .Yod, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 46 ∧ verseTotal .Hebrew v1_69 = 4441 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:21 (Pym 40, 2872). -/
def v1_70 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Tet, .Ayin],
    [.Lamed, .KafFinal],
    [.Alef, .Shin, .Resh, .He],
    [.Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Alef, .Tsadi, .Lamed],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 40 ∧ verseTotal .Hebrew v1_70 = 2872 := ⟨rfl, rfl⟩

/-- Deuteronomy 16:22 (Pym 28, 1718). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Qof, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Tsadi, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 28 ∧ verseTotal .Hebrew v1_71 = 1718 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:1 (Pym 60, 3550). -/
def v1_72 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Shin, .Vav, .Resh],
    [.Vav, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Mem, .Vav, .MemFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Ayin],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 60 ∧ verseTotal .Hebrew v1_72 = 3550 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:2 (Pym 80, 5593). -/
def v1_73 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Bet, .Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Bet, .Resh, .Yod, .Tav, .Vav]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 80 ∧ verseTotal .Hebrew v1_73 = 5593 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:3 (Pym 62, 3862). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Dalet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Shin],
    [.Alef, .Vav],
    [.Lamed, .Yod, .Resh, .Het],
    [.Alef, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 62 ∧ verseTotal .Hebrew v1_74 = 3862 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:4 (Pym 56, 4933). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Dalet],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Vav, .Dalet, .Resh, .Shin, .Tav],
    [.He, .Yod, .Tet, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Mem, .Tav],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Nun, .Ayin, .Shin, .Tav, .He],
    [.He, .Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 56 ∧ verseTotal .Hebrew v1_75 = 4933 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:5 (Pym 83, 7019). -/
def v1_76 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Samekh, .Qof, .Lamed, .Tav, .MemFinal],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Vav]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 83 ∧ verseTotal .Hebrew v1_76 = 7019 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:6 (Pym 44, 3145). -/
def v1_77 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.He, .Mem, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 44 ∧ verseTotal .Hebrew v1_77 = 3145 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:7 (Pym 52, 3386). -/
def v1_78 : VerseOf .Hebrew := [
    [.Yod, .Dalet],
    [.He, .Ayin, .Dalet, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Alef, .Het, .Resh, .Nun, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 52 ∧ verseTotal .Hebrew v1_78 = 3386 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:8 (Pym 94, 5195). -/
def v1_79 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Mem, .Mem, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Yod, .NunFinal],
    [.Dalet, .MemFinal],
    [.Lamed, .Dalet, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Dalet, .Yod, .NunFinal],
    [.Lamed, .Dalet, .Yod, .NunFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Nun, .Gimel, .Ayin],
    [.Lamed, .Nun, .Gimel, .Ayin],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Yod, .Bet, .Tav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Qof, .Mem, .Tav],
    [.Vav, .Ayin, .Lamed, .Yod, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Vav]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 94 ∧ verseTotal .Hebrew v1_79 = 5195 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:9 (Pym 62, 3810). -/
def v1_80 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.He, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Dalet, .Resh, .Shin, .Tav],
    [.Vav, .He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.He, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 62 ∧ verseTotal .Hebrew v1_80 = 3810 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:10 (Pym 66, 5381). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Resh, .Vav, .KafFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 66 ∧ verseTotal .Hebrew v1_81 = 5381 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:11 (Pym 70, 5741). -/
def v1_82 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Resh, .Vav, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .KafFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Lamed]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 70 ∧ verseTotal .Hebrew v1_82 = 5741 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:12 (Pym 85, 6897). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Bet, .Zayin, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Ayin, .Mem, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Shin, .Pe, .Tet],
    [.Vav, .Mem, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 85 ∧ verseTotal .Hebrew v1_83 = 6897 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:13 (Pym 28, 1024). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Yod, .Dalet, .Vav, .NunFinal],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 28 ∧ verseTotal .Hebrew v1_84 = 1024 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:14 (Pym 75, 5876). -/
def v1_85 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav, .He],
    [.Bet, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Shin, .Yod, .Mem, .He],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav, .Yod]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 75 ∧ verseTotal .Hebrew v1_85 = 5876 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:15 (Pym 83, 6109). -/
def v1_86 : VerseOf .Hebrew := [
    [.Shin, .Vav, .MemFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Mem, .Qof, .Resh, .Bet],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Tav, .Tav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Kaf, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 83 ∧ verseTotal .Hebrew v1_86 = 6109 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:16 (Pym 77, 4600). -/
def v1_87 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Bet, .He],
    [.Lamed, .Vav],
    [.Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Resh, .Bet, .Vav, .Tav],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Pe, .Vav, .NunFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.He, .Zayin, .He],
    [.Ayin, .Vav, .Dalet]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 77 ∧ verseTotal .Hebrew v1_87 = 4600 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:17 (Pym 43, 1558). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Bet, .He],
    [.Lamed, .Vav],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Lamed, .Alef],
    [.Yod, .Resh, .Bet, .He],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 43 ∧ verseTotal .Hebrew v1_88 = 1558 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:18 (Pym 62, 4631). -/
def v1_89 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Shin, .Bet, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .Nun, .He],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 62 ∧ verseTotal .Hebrew v1_89 = 4631 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:19 (Pym 85, 5717). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Qof, .Resh, .Alef],
    [.Bet, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Lamed, .Mem, .Dalet],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Ayin, .Shin, .Tav, .MemFinal]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 85 ∧ verseTotal .Hebrew v1_90 = 5717 := ⟨rfl, rfl⟩

/-- Deuteronomy 17:20 (Pym 81, 4394). -/
def v1_91 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Resh, .Vav, .MemFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Samekh, .Vav, .Resh],
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Resh, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 81 ∧ verseTotal .Hebrew v1_91 = 4394 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:1 (Pym 59, 2556). -/
def v1_92 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Shin, .Bet, .Tet],
    [.Lamed, .Vav, .Yod],
    [.Het, .Lamed, .Qof],
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Het, .Lamed, .Tav, .Vav],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 59 ∧ verseTotal .Hebrew v1_92 = 2556 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:2 (Pym 42, 1820). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 42 ∧ verseTotal .Hebrew v1_93 = 1820 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:3 (Pym 67, 3666). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Zayin, .Bet, .Het, .Yod],
    [.He, .Zayin, .Bet, .Het],
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Resh],
    [.Alef, .MemFinal],
    [.Shin, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .He, .NunFinal],
    [.He, .Zayin, .Resh, .Ayin],
    [.Vav, .He, .Lamed, .Het, .Yod, .Yod, .MemFinal],
    [.Vav, .He, .Qof, .Bet, .He]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 67 ∧ verseTotal .Hebrew v1_94 = 3666 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:4 (Pym 37, 4223). -/
def v1_95 : VerseOf .Hebrew := [
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Dalet, .Gimel, .Nun, .KafFinal],
    [.Tav, .Yod, .Resh, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .He, .Resh, .KafFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Gimel, .Zayin],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 37 ∧ verseTotal .Hebrew v1_95 = 4223 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:5 (Pym 54, 2454). -/
def v1_96 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Vav],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Shin, .Bet, .Tet, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Shin, .Resh, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 54 ∧ verseTotal .Hebrew v1_96 = 2454 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:6 (Pym 68, 4313). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Bet, .Alef],
    [.He, .Lamed, .Vav, .Yod],
    [.Mem, .Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Gimel, .Resh],
    [.Shin, .MemFinal],
    [.Vav, .Bet, .Alef],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Vav, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 68 ∧ verseTotal .Hebrew v1_97 = 4313 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:7 (Pym 44, 2217). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Resh, .Tav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 44 ∧ verseTotal .Hebrew v1_98 = 2217 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:8 (Pym 28, 1229). -/
def v1_99 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Qof],
    [.Kaf, .Het, .Lamed, .Qof],
    [.Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Lamed, .Bet, .Dalet],
    [.Mem, .Mem, .Kaf, .Resh, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .Vav, .Tav]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 28 ∧ verseTotal .Hebrew v1_99 = 1229 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:9 (Pym 55, 4232). -/
def v1_100 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Mem, .Dalet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 55 ∧ verseTotal .Hebrew v1_100 = 4232 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:10 (Pym 46, 2807). -/
def v1_101 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .KafFinal],
    [.Mem, .Ayin, .Bet, .Yod, .Resh],
    [.Bet, .Nun, .Vav],
    [.Vav, .Bet, .Tav, .Vav],
    [.Bet, .Alef, .Shin],
    [.Qof, .Samekh, .MemFinal],
    [.Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Vav, .Nun, .NunFinal],
    [.Vav, .Mem, .Nun, .Het, .Shin],
    [.Vav, .Mem, .Kaf, .Shin, .PeFinal]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 46 ∧ verseTotal .Hebrew v1_101 = 2807 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:11 (Pym 31, 1958). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Het, .Bet, .Resh],
    [.Het, .Bet, .Resh],
    [.Vav, .Shin, .Alef, .Lamed],
    [.Alef, .Vav, .Bet],
    [.Vav, .Yod, .Dalet, .Ayin, .Nun, .Yod],
    [.Vav, .Dalet, .Resh, .Shin],
    [.Alef, .Lamed],
    [.He, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 31 ∧ verseTotal .Hebrew v1_102 = 1958 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:12 (Pym 57, 3685). -/
def v1_103 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Vav, .Bet, .Gimel, .Lamed, .Lamed],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Vav, .Resh, .Yod, .Shin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 57 ∧ verseTotal .Hebrew v1_103 = 3685 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:13 (Pym 19, 1112). -/
def v1_104 : VerseOf .Hebrew := [
    [.Tav, .Mem, .Yod, .MemFinal],
    [.Tav, .He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 19 ∧ verseTotal .Hebrew v1_104 = 1112 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:14 (Pym 68, 4164). -/
def v1_105 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Resh, .Shin],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Nun, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Qof, .Samekh, .Mem, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 68 ∧ verseTotal .Hebrew v1_105 = 4164 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:15 (Pym 43, 1839). -/
def v1_106 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Yod, .Alef],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Mem, .Alef, .Het, .Yod, .KafFinal],
    [.Kaf, .Mem, .Nun, .Yod],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Tav, .Shin, .Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 43 ∧ verseTotal .Hebrew v1_106 = 1839 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:16 (Pym 91, 5421). -/
def v1_107 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Alef, .Lamed, .Tav],
    [.Mem, .Ayin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Qof, .He, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .PeFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Shin],
    [.He, .Gimel, .Dalet, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Alef, .He],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 91 ∧ verseTotal .Hebrew v1_107 = 5421 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:17 (Pym 25, 1079). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod],
    [.He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 25 ∧ verseTotal .Hebrew v1_108 = 1079 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:18 (Pym 58, 3364). -/
def v1_109 : VerseOf .Hebrew := [
    [.Nun, .Bet, .Yod, .Alef],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.Kaf, .Mem, .Vav, .KafFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Vav, .Nun, .Vav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 58 ∧ verseTotal .Hebrew v1_109 = 3364 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:19 (Pym 46, 3352). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Mem, .Ayin, .Mem, .Vav]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 46 ∧ verseTotal .Hebrew v1_110 = 3352 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:20 (Pym 75, 5047). -/
def v1_111 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Zayin, .Yod, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Shin, .Mem, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Bet, .Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 75 ∧ verseTotal .Hebrew v1_111 = 5047 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:21 (Pym 38, 2275). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Yod, .Kaf, .He],
    [.Nun, .Dalet, .Ayin],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 38 ∧ verseTotal .Hebrew v1_112 = 2275 := ⟨rfl, rfl⟩

/-- Deuteronomy 18:22 (Pym 81, 3605). -/
def v1_113 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.He, .Vav, .Alef],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Zayin, .Dalet, .Vav, .NunFinal],
    [.Dalet, .Bet, .Resh, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 81 ∧ verseTotal .Hebrew v1_113 = 3605 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:1 (Pym 70, 5568). -/
def v1_114 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Kaf, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Bet, .Tav, .Yod, .He, .MemFinal]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 70 ∧ verseTotal .Hebrew v1_114 = 5568 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:2 (Pym 45, 4269). -/
def v1_115 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Bet, .Dalet, .Yod, .Lamed],
    [.Lamed, .KafFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 45 ∧ verseTotal .Hebrew v1_115 = 4269 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:3 (Pym 59, 4134). -/
def v1_116 : VerseOf .Hebrew := [
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Het, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.Resh, .Tsadi, .Het]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 59 ∧ verseTotal .Hebrew v1_116 = 4134 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:4 (Pym 61, 4875). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.Dalet, .Bet, .Resh],
    [.He, .Resh, .Tsadi, .Het],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Vav, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Bet, .Lamed, .Yod],
    [.Dalet, .Ayin, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Shin, .Nun, .Alef],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Mem, .Lamed],
    [.Shin, .Lamed, .Shin, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 61 ∧ verseTotal .Hebrew v1_117 = 4875 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:5 (Pym 96, 6031). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Yod, .Ayin, .Resh],
    [.Lamed, .Het, .Tet, .Bet],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Nun, .Dalet, .Het, .He],
    [.Yod, .Dalet, .Vav],
    [.Bet, .Gimel, .Resh, .Zayin, .NunFinal],
    [.Lamed, .Kaf, .Resh, .Tav],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Nun, .Shin, .Lamed],
    [.He, .Bet, .Resh, .Zayin, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Mem, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Mem, .Tav],
    [.He, .Vav, .Alef],
    [.Yod, .Nun, .Vav, .Samekh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Het, .Yod]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 96 ∧ verseTotal .Hebrew v1_118 = 6031 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:6 (Pym 88, 5065). -/
def v1_119 : VerseOf .Hebrew := [
    [.Pe, .NunFinal],
    [.Yod, .Resh, .Dalet, .PeFinal],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Resh, .Tsadi, .Het],
    [.Kaf, .Yod],
    [.Yod, .Het, .MemFinal],
    [.Lamed, .Bet, .Bet, .Vav],
    [.Vav, .He, .Shin, .Yod, .Gimel, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Bet, .He],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Kaf, .He, .Vav],
    [.Nun, .Pe, .Shin],
    [.Vav, .Lamed, .Vav],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Nun, .Alef],
    [.He, .Vav, .Alef],
    [.Lamed, .Vav],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 88 ∧ verseTotal .Hebrew v1_119 = 5065 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:7 (Pym 30, 2124). -/
def v1_120 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Bet, .Dalet, .Yod, .Lamed],
    [.Lamed, .KafFinal]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 30 ∧ verseTotal .Hebrew v1_120 = 2124 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:8 (Pym 66, 5534). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Yod, .Resh, .Het, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Lamed, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 66 ∧ verseTotal .Hebrew v1_121 = 5534 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:9 (Pym 100, 7415). -/
def v1_122 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Shin, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Alef, .He, .Bet, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Tav],
    [.Lamed, .KafFinal],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Lamed, .Shin],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 100 ∧ verseTotal .Hebrew v1_122 = 7415 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:10 (Pym 53, 2752). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Dalet, .Mem, .Yod, .MemFinal]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 53 ∧ verseTotal .Hebrew v1_123 = 2752 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:11 (Pym 58, 3381). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Yod, .Shin],
    [.Shin, .Nun, .Alef],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Resh, .Bet],
    [.Lamed, .Vav],
    [.Vav, .Qof, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .He, .Kaf, .He, .Vav],
    [.Nun, .Pe, .Shin],
    [.Vav, .Mem, .Tav],
    [.Vav, .Nun, .Samekh],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 58 ∧ verseTotal .Hebrew v1_124 = 3381 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:12 (Pym 44, 3204). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Lamed, .Het, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Gimel, .Alef, .Lamed],
    [.He, .Dalet, .MemFinal],
    [.Vav, .Mem, .Tav]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 44 ∧ verseTotal .Hebrew v1_125 = 3204 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:13 (Pym 37, 2312). -/
def v1_126 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.Dalet, .MemFinal],
    [.He, .Nun, .Qof, .Yod],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tet, .Vav, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 37 ∧ verseTotal .Hebrew v1_126 = 2312 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:14 (Pym 65, 5848). -/
def v1_127 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .Gimel],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Resh, .Ayin, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Bet, .Lamed, .Vav],
    [.Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Het, .Lamed, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Nun, .Het, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 65 ∧ verseTotal .Hebrew v1_127 = 5848 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:15 (Pym 74, 3888). -/
def v1_128 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Het, .Dalet],
    [.Bet, .Alef, .Yod, .Shin],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Het, .Tet, .Alef, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Het, .Tet, .Alef],
    [.Alef, .Shin, .Resh],
    [.Yod, .Het, .Tet, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 74 ∧ verseTotal .Hebrew v1_128 = 3888 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:16 (Pym 25, 1510). -/
def v1_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Het, .Mem, .Samekh],
    [.Bet, .Alef, .Yod, .Shin],
    [.Lamed, .Ayin, .Nun, .Vav, .Tav],
    [.Bet, .Vav],
    [.Samekh, .Resh, .He]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 25 ∧ verseTotal .Hebrew v1_129 = 1510 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:17 (Pym 64, 3315). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Mem, .Dalet, .Vav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Resh, .Yod, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 64 ∧ verseTotal .Hebrew v1_130 = 3315 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:18 (Pym 38, 2557). -/
def v1_131 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Resh, .Shin, .Vav],
    [.He, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.He, .Yod, .Tet, .Bet],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Dalet],
    [.Shin, .Qof, .Resh],
    [.He, .Ayin, .Dalet],
    [.Shin, .Qof, .Resh],
    [.Ayin, .Nun, .He],
    [.Bet, .Alef, .Het, .Yod, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 38 ∧ verseTotal .Hebrew v1_131 = 2557 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:19 (Pym 38, 3646). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Zayin, .Mem, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 38 ∧ verseTotal .Hebrew v1_132 = 3646 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:20 (Pym 48, 3182). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Resh, .Ayin],
    [.He, .Zayin, .He],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 48 ∧ verseTotal .Hebrew v1_133 = 3182 := ⟨rfl, rfl⟩

/-- Deuteronomy 19:21 (Pym 42, 2985). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Nun, .Pe, .Shin],
    [.Bet, .Nun, .Pe, .Shin],
    [.Ayin, .Yod, .NunFinal],
    [.Bet, .Ayin, .Yod, .NunFinal],
    [.Shin, .NunFinal],
    [.Bet, .Shin, .NunFinal],
    [.Yod, .Dalet],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Gimel, .Lamed],
    [.Bet, .Resh, .Gimel, .Lamed]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 42 ∧ verseTotal .Hebrew v1_134 = 2985 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:1 (Pym 74, 4055). -/
def v1_135 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Resh, .Alef, .Yod, .Tav],
    [.Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Mem, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Mem, .Ayin, .Lamed, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 74 ∧ verseTotal .Hebrew v1_135 = 4055 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:2 (Pym 35, 1364). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Gimel, .Shin],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 35 ∧ verseTotal .Hebrew v1_136 = 1364 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:3 (Pym 81, 5033). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .KafFinal],
    [.Lamed, .Bet, .Bet, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Pe, .Zayin, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Resh, .Tsadi, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 81 ∧ verseTotal .Hebrew v1_137 = 5033 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:4 (Pym 46, 1670). -/
def v1_138 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .He, .Lamed, .KafFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Ayin, .MemFinal],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 46 ∧ verseTotal .Hebrew v1_138 = 1670 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:5 (Pym 82, 5175). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Bet, .Resh, .Vav],
    [.He, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Het, .Dalet, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Het, .Nun, .Kaf, .Vav],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Yod, .Het, .Nun, .Kaf, .Nun, .Vav]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 82 ∧ verseTotal .Hebrew v1_139 = 5175 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:6 (Pym 60, 3570). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Ayin],
    [.Kaf, .Resh, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Het, .Lamed, .Lamed, .Vav],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Yod, .Het, .Lamed, .Lamed, .Nun, .Vav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 60 ∧ verseTotal .Hebrew v1_140 = 3570 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:7 (Pym 59, 4096). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Resh, .Shin],
    [.Alef, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Qof, .Het, .He],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Yod, .Qof, .Het, .Nun, .He]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 59 ∧ verseTotal .Hebrew v1_141 = 4096 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:8 (Pym 74, 3701). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Vav],
    [.He, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Yod, .Resh, .Alef],
    [.Vav, .Resh, .KafFinal],
    [.He, .Lamed, .Bet, .Bet],
    [.Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Samekh],
    [.Alef, .Tav],
    [.Lamed, .Bet, .Bet],
    [.Alef, .Het, .Yod, .Vav],
    [.Kaf, .Lamed, .Bet, .Bet, .Vav]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 74 ∧ verseTotal .Hebrew v1_142 = 3701 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:9 (Pym 43, 3265). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Kaf, .Lamed, .Tav],
    [.He, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Vav],
    [.Shin, .Resh, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Alef, .Shin],
    [.He, .Ayin, .MemFinal]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 43 ∧ verseTotal .Hebrew v1_143 = 3265 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:10 (Pym 34, 2430). -/
def v1_144 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .Yod, .He],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 34 ∧ verseTotal .Hebrew v1_144 = 2430 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:11 (Pym 52, 2235). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Vav, .Pe, .Tav, .Het, .He],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef],
    [.Bet, .He],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Samekh],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav, .KafFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 52 ∧ verseTotal .Hebrew v1_145 = 2235 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:12 (Pym 34, 2833). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Tsadi, .Resh, .Tav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 34 ∧ verseTotal .Hebrew v1_146 = 2833 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:13 (Pym 38, 2099). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Kaf, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Vav, .Resh, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 38 ∧ verseTotal .Hebrew v1_147 = 2099 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:14 (Pym 74, 5015). -/
def v1_148 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal],
    [.Vav, .He, .Bet, .He, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed, .He],
    [.Tav, .Bet, .Zayin],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 74 ∧ verseTotal .Hebrew v1_148 = 5015 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:15 (Pym 46, 3125). -/
def v1_149 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Het, .Qof, .Tav],
    [.Mem, .Mem, .KafFinal],
    [.Mem, .Alef, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Ayin, .Resh, .Yod],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.He, .Nun, .He]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 46 ∧ verseTotal .Hebrew v1_149 = 3125 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:16 (Pym 48, 2961). -/
def v1_150 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Mem, .Ayin, .Resh, .Yod],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Alef],
    [.Tav, .Het, .Yod, .He],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Mem, .He]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 48 ∧ verseTotal .Hebrew v1_150 = 2961 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:17 (Pym 61, 3036). -/
def v1_151 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Het, .Resh, .MemFinal],
    [.Tav, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 61 ∧ verseTotal .Hebrew v1_151 = 3036 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:18 (Pym 62, 4691). -/
def v1_152 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Mem, .Dalet, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Tav, .Vav, .Ayin, .Bet, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 62 ∧ verseTotal .Hebrew v1_152 = 4691 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:19 (Pym 102, 7821). -/
def v1_153 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Vav, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Tav, .Pe, .Shin, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .He],
    [.Lamed, .Nun, .Dalet, .Het],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .Resh, .Zayin, .NunFinal],
    [.Kaf, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Vav, .Alef, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Bet, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 102 ∧ verseTotal .Hebrew v1_153 = 7821 := ⟨rfl, rfl⟩

/-- Deuteronomy 20:20 (Pym 73, 6923). -/
def v1_154 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .TsadiFinal],
    [.Mem, .Alef, .Kaf, .Lamed],
    [.He, .Vav, .Alef],
    [.Alef, .Tav, .Vav],
    [.Tav, .Shin, .Het, .Yod, .Tav],
    [.Vav, .Kaf, .Resh, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Mem, .Tsadi, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Dalet],
    [.Resh, .Dalet, .Tav, .He]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 73 ∧ verseTotal .Hebrew v1_154 = 6923 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:1 (Pym 55, 3087). -/
def v1_155 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Het, .Lamed, .Lamed],
    [.Bet, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Nun, .Pe, .Lamed],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Dalet, .Ayin],
    [.Mem, .Yod],
    [.He, .Kaf, .He, .Vav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 55 ∧ verseTotal .Hebrew v1_155 = 3087 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:2 (Pym 40, 2189). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Zayin, .Qof, .Nun, .Yod, .KafFinal],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .KafFinal],
    [.Vav, .Mem, .Dalet, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Samekh, .Bet, .Yod, .Bet, .Tav],
    [.He, .Het, .Lamed, .Lamed]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 40 ∧ verseTotal .Hebrew v1_156 = 2189 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:3 (Pym 65, 3765). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Qof, .Resh, .Bet, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Lamed, .Lamed],
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Shin, .Kaf, .He],
    [.Bet, .Ayin, .Lamed]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 65 ∧ verseTotal .Hebrew v1_157 = 3765 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:4 (Pym 70, 4046). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Resh, .Dalet, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Alef, .Lamed],
    [.Nun, .Het, .Lamed],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Resh, .Ayin],
    [.Vav, .Ayin, .Resh, .Pe, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.Bet, .Nun, .Het, .Lamed]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 70 ∧ verseTotal .Hebrew v1_158 = 4046 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:5 (Pym 72, 3251). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Shin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Vav, .Yod],
    [.Kaf, .Yod],
    [.Bet, .MemFinal],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Bet, .Resh, .KafFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Yod, .He, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Resh, .Yod, .Bet],
    [.Vav, .Kaf, .Lamed],
    [.Nun, .Gimel, .Ayin]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 72 ∧ verseTotal .Hebrew v1_159 = 3251 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:6 (Pym 56, 2439). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.He, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Lamed, .Lamed],
    [.Yod, .Resh, .Het, .Tsadi, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Gimel, .Lamed, .He],
    [.He, .Ayin, .Resh, .Vav, .Pe, .He],
    [.Bet, .Nun, .Het, .Lamed]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 56 ∧ verseTotal .Hebrew v1_160 = 2439 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:7 (Pym 40, 1808). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Vav],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Yod, .Dalet, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Pe, .Kaf, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 40 ∧ verseTotal .Hebrew v1_161 = 1808 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:8 (Pym 57, 4568). -/
def v1_162 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .Resh],
    [.Lamed, .Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Pe, .Dalet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Tav, .NunFinal],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Bet, .Qof, .Resh, .Bet],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Nun, .Kaf, .Pe, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .Dalet, .MemFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 57 ∧ verseTotal .Hebrew v1_162 = 4568 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:9 (Pym 39, 3148). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Bet, .Ayin, .Resh],
    [.He, .Dalet, .MemFinal],
    [.He, .Nun, .Qof, .Yod],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .He],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 39 ∧ verseTotal .Hebrew v1_163 = 3148 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:10 (Pym 45, 2493). -/
def v1_164 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Shin, .Bet, .Yod, .Tav],
    [.Shin, .Bet, .Yod, .Vav]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 45 ∧ verseTotal .Hebrew v1_164 = 2493 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:11 (Pym 37, 4479). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Yod, .Tav],
    [.Bet, .Shin, .Bet, .Yod, .He],
    [.Alef, .Shin, .Tav],
    [.Yod, .Pe, .Tav],
    [.Tav, .Alef, .Resh],
    [.Vav, .Het, .Shin, .Qof, .Tav],
    [.Bet, .He],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 37 ∧ verseTotal .Hebrew v1_165 = 4479 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:12 (Pym 39, 3884). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Gimel, .Lamed, .Het, .He],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .He],
    [.Vav, .Ayin, .Shin, .Tav, .He],
    [.Alef, .Tav],
    [.Tsadi, .Pe, .Resh, .Nun, .Yod, .He]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 39 ∧ verseTotal .Hebrew v1_166 = 3884 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:13 (Pym 86, 6374). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .He, .Samekh, .Yod, .Resh, .He],
    [.Alef, .Tav],
    [.Shin, .Mem, .Lamed, .Tav],
    [.Shin, .Bet, .Yod, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Shin, .Bet, .He],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Bet, .Kaf, .Tav, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .He],
    [.Yod, .Resh, .Het],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Kaf, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Bet, .Ayin, .Lamed, .Tav, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 86 ∧ verseTotal .Hebrew v1_167 = 6374 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:14 (Pym 61, 6063). -/
def v1_168 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav],
    [.Bet, .He],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .He],
    [.Lamed, .Nun, .Pe, .Shin, .He],
    [.Vav, .Mem, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Kaf, .Resh, .Nun, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Ayin, .Mem, .Resh],
    [.Bet, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Nun, .Yod, .Tav, .He]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 61 ∧ verseTotal .Hebrew v1_168 = 6063 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:15 (Pym 79, 4474). -/
def v1_169 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .He, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Shin, .Tav, .Yod],
    [.Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Het, .Tav],
    [.Alef, .He, .Vav, .Bet, .He],
    [.Vav, .He, .Alef, .Het, .Tav],
    [.Shin, .Nun, .Vav, .Alef, .He],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .He, .Vav, .Bet, .He],
    [.Vav, .He, .Shin, .Nun, .Vav, .Alef, .He],
    [.Vav, .He, .Yod, .He],
    [.He, .Bet, .NunFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Lamed, .Shin, .Nun, .Yod, .Alef, .He]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 79 ∧ verseTotal .Hebrew v1_169 = 4474 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:16 (Pym 68, 3342). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Nun, .Het, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Alef, .He, .Vav, .Bet, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.He, .Shin, .Nun, .Vav, .Alef, .He],
    [.He, .Bet, .Kaf, .Resh]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 68 ∧ verseTotal .Hebrew v1_170 = 3342 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:17 (Pym 67, 5110). -/
def v1_171 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Kaf, .Resh],
    [.Bet, .NunFinal],
    [.He, .Shin, .Nun, .Vav, .Alef, .He],
    [.Yod, .Kaf, .Yod, .Resh],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Vav],
    [.Pe, .Yod],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Alef, .Nun, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Shin, .Pe, .Tet],
    [.He, .Bet, .Kaf, .Resh, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 67 ∧ verseTotal .Hebrew v1_171 = 5110 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:18 (Pym 65, 3283). -/
def v1_172 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Bet, .NunFinal],
    [.Samekh, .Vav, .Resh, .Resh],
    [.Vav, .Mem, .Vav, .Resh, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Bet, .Qof, .Vav, .Lamed],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 65 ∧ verseTotal .Hebrew v1_172 = 3283 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:19 (Pym 45, 2680). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Shin, .Vav],
    [.Bet, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 45 ∧ verseTotal .Hebrew v1_173 = 2680 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:20 (Pym 50, 2431). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Bet, .Nun, .Nun, .Vav],
    [.Zayin, .He],
    [.Samekh, .Vav, .Resh, .Resh],
    [.Vav, .Mem, .Resh, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Nun, .Vav],
    [.Zayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Samekh, .Bet, .Alef]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 50 ∧ verseTotal .Hebrew v1_174 = 2431 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:21 (Pym 56, 4069). -/
def v1_175 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Gimel, .Mem, .He, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 56 ∧ verseTotal .Hebrew v1_175 = 4069 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:22 (Pym 38, 3242). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Alef, .Yod, .Shin],
    [.Het, .Tet, .Alef],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Vav, .Tav],
    [.Vav, .He, .Vav, .Mem, .Tav],
    [.Vav, .Tav, .Lamed, .Yod, .Tav],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Ayin, .TsadiFinal]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 38 ∧ verseTotal .Hebrew v1_176 = 3242 := ⟨rfl, rfl⟩

/-- Deuteronomy 21:23 (Pym 86, 6156). -/
def v1_177 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Yod, .NunFinal],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Kaf, .Yod],
    [.Qof, .Bet, .Vav, .Resh],
    [.Tav, .Qof, .Bet, .Resh, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Qof, .Lamed, .Lamed, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Tav, .Lamed, .Vav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tet, .Mem, .Alef],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 86 ∧ verseTotal .Hebrew v1_177 = 6156 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:1 (Pym 50, 4583). -/
def v1_178 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Shin, .Vav, .Resh],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.Alef, .Tav],
    [.Shin, .Yod, .Vav],
    [.Nun, .Dalet, .Het, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Ayin, .Lamed, .Mem, .Tav],
    [.Mem, .He, .MemFinal],
    [.He, .Shin, .Bet],
    [.Tav, .Shin, .Yod, .Bet, .MemFinal],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 50 ∧ verseTotal .Hebrew v1_178 = 4583 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:2 (Pym 67, 4390). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Vav],
    [.Vav, .Alef, .Samekh, .Pe, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Ayin, .Dalet],
    [.Dalet, .Resh, .Shin],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Shin, .Bet, .Tav, .Vav],
    [.Lamed, .Vav]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 67 ∧ verseTotal .Hebrew v1_179 = 4390 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:3 (Pym 72, 6817). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Het, .Mem, .Resh, .Vav],
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Shin, .Mem, .Lamed, .Tav, .Vav],
    [.Vav, .Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Bet, .Dalet, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Bet, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Mem, .Tsadi, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Tav, .Ayin, .Lamed, .MemFinal]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 72 ∧ verseTotal .Hebrew v1_180 = 6817 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:4 (Pym 51, 4133). -/
def v1_181 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.Het, .Mem, .Vav, .Resh],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.Shin, .Vav, .Resh, .Vav],
    [.Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .He, .Tav, .Ayin, .Lamed, .Mem, .Tav],
    [.Mem, .He, .MemFinal],
    [.He, .Qof, .MemFinal],
    [.Tav, .Qof, .Yod, .MemFinal],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 51 ∧ verseTotal .Hebrew v1_181 = 4133 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:5 (Pym 58, 3853). -/
def v1_182 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Kaf, .Lamed, .Yod],
    [.Gimel, .Bet, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Shin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Lamed, .Bet, .Shin],
    [.Gimel, .Bet, .Resh],
    [.Shin, .Mem, .Lamed, .Tav],
    [.Alef, .Shin, .He],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 58 ∧ verseTotal .Hebrew v1_182 = 3853 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:6 (Pym 89, 4640). -/
def v1_183 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Resh, .Alef],
    [.Qof, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Ayin, .TsadiFinal],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Pe, .Resh, .Het, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Bet, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .MemFinal],
    [.Resh, .Bet, .Tsadi, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Pe, .Resh, .Het, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.He, .Alef, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 89 ∧ verseTotal .Hebrew v1_183 = 4640 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:7 (Pym 45, 3598). -/
def v1_184 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Het],
    [.Tav, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Tav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Alef, .Resh, .Kaf, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 45 ∧ verseTotal .Hebrew v1_184 = 3598 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:8 (Pym 54, 4034). -/
def v1_185 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Het, .Dalet, .Shin],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Mem, .Ayin, .Qof, .He],
    [.Lamed, .Gimel, .Gimel, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Dalet, .Mem, .Yod, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Pe, .Lamed],
    [.He, .Nun, .Pe, .Lamed],
    [.Mem, .Mem, .Nun, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 54 ∧ verseTotal .Hebrew v1_185 = 4034 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:9 (Pym 47, 4644). -/
def v1_186 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Kaf, .Lamed, .Alef, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Qof, .Dalet, .Shin],
    [.He, .Mem, .Lamed, .Alef, .He],
    [.He, .Zayin, .Resh, .Ayin],
    [.Alef, .Shin, .Resh],
    [.Tav, .Zayin, .Resh, .Ayin],
    [.Vav, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.He, .Kaf, .Resh, .MemFinal]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 47 ∧ verseTotal .Hebrew v1_186 = 4644 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:10 (Pym 19, 1731). -/
def v1_187 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Het, .Resh, .Shin],
    [.Bet, .Shin, .Vav, .Resh],
    [.Vav, .Bet, .Het, .Mem, .Resh],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 19 ∧ verseTotal .Hebrew v1_187 = 1731 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:11 (Pym 24, 2393). -/
def v1_188 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Bet, .Shin],
    [.Shin, .Ayin, .Tet, .Nun, .Zayin],
    [.Tsadi, .Mem, .Resh],
    [.Vav, .Pe, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 24 ∧ verseTotal .Hebrew v1_188 = 2393 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:12 (Pym 36, 3340). -/
def v1_189 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Kaf, .Nun, .Pe, .Vav, .Tav],
    [.Kaf, .Samekh, .Vav, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Kaf, .Samekh, .He],
    [.Bet, .He]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 36 ∧ verseTotal .Hebrew v1_189 = 3340 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:13 (Pym 23, 1182). -/
def v1_190 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .He],
    [.Vav, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Shin, .Nun, .Alef, .He]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 23 ∧ verseTotal .Hebrew v1_190 = 1182 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:14 (Pym 73, 5396). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Lamed, .He],
    [.Ayin, .Lamed, .Yod, .Lamed, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Shin, .MemFinal],
    [.Resh, .Ayin],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Qof, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .He],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 73 ∧ verseTotal .Hebrew v1_191 = 5396 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:15 (Pym 48, 2895). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Alef, .Mem, .He],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Bet, .Tav, .Vav, .Lamed, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Shin, .Ayin, .Resh, .He]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 48 ∧ verseTotal .Hebrew v1_192 = 2895 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:16 (Pym 45, 3567). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Shin, .Nun, .Alef, .He]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 45 ∧ verseTotal .Hebrew v1_193 = 3567 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:17 (Pym 74, 5493). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Lamed, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Lamed, .Bet, .Tav, .KafFinal],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He],
    [.Bet, .Tav, .Vav, .Lamed, .Yod],
    [.Bet, .Tav, .Yod],
    [.Vav, .Pe, .Resh, .Shin, .Vav],
    [.He, .Shin, .Mem, .Lamed, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 74 ∧ verseTotal .Hebrew v1_194 = 5493 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:18 (Pym 31, 2025). -/
def v1_195 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 31 ∧ verseTotal .Hebrew v1_195 = 2025 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:19 (Pym 79, 5545). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Shin, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Alef, .He],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh, .He],
    [.Kaf, .Yod],
    [.He, .Vav, .Tsadi, .Yod, .Alef],
    [.Shin, .MemFinal],
    [.Resh, .Ayin],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Lamed, .Shin, .Lamed, .Het, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 79 ∧ verseTotal .Hebrew v1_196 = 5545 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:20 (Pym 33, 1792). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Mem, .Tav],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .Tav, .Vav, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Nun, .Ayin, .Resh]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 33 ∧ verseTotal .Hebrew v1_197 = 1792 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:21 (Pym 90, 6881). -/
def v1_198 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Samekh, .Qof, .Lamed, .Vav, .He],
    [.Alef, .Nun, .Shin, .Yod],
    [.Ayin, .Yod, .Resh, .He],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Tav, .He],
    [.Nun, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Zayin, .Nun, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 90 ∧ verseTotal .Hebrew v1_198 = 6881 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:22 (Pym 68, 5639). -/
def v1_199 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .Mem, .Tav, .Vav],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Shin, .He],
    [.Vav, .He, .Alef, .Shin, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 68 ∧ verseTotal .Hebrew v1_199 = 5639 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:23 (Pym 42, 2888). -/
def v1_200 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Nun, .Ayin, .Resh],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Resh, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Vav, .Mem, .Tsadi, .Alef, .He],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 42 ∧ verseTotal .Hebrew v1_200 = 2888 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:24 (Pym 110, 10355). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Samekh, .Qof, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Nun, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 110 ∧ verseTotal .Hebrew v1_201 = 10355 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:25 (Pym 66, 4736). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Alef, .Resh, .Shin, .He],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .He],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Vav, .Mem, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Lamed, .Bet, .Dalet, .Vav]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 66 ∧ verseTotal .Hebrew v1_202 = 4736 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:26 (Pym 63, 4680). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Het, .Tet, .Alef],
    [.Mem, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Resh, .Tsadi, .Het, .Vav],
    [.Nun, .Pe, .Shin],
    [.Kaf, .NunFinal],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 63 ∧ verseTotal .Hebrew v1_203 = 4680 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:27 (Pym 35, 2146). -/
def v1_204 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Mem, .Tsadi, .Alef, .He],
    [.Tsadi, .Ayin, .Qof, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.He, .Mem, .Alef, .Resh, .Shin, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin],
    [.Lamed, .He]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 35 ∧ verseTotal .Hebrew v1_204 = 2146 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:28 (Pym 44, 3710). -/
def v1_205 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Nun, .Ayin, .Resh],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Shin, .He],
    [.Vav, .Tav, .Pe, .Shin, .He],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Vav, .Nun, .Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 44 ∧ verseTotal .Hebrew v1_205 = 3710 := ⟨rfl, rfl⟩

/-- Deuteronomy 22:29 (Pym 67, 4978). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .NunFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .He],
    [.Lamed, .Alef, .Bet, .Yod],
    [.He, .Nun, .Ayin, .Resh],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Alef, .Shin, .He],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Het, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 67 ∧ verseTotal .Hebrew v1_206 = 4978 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:1 (Pym 31, 1835). -/
def v1_207 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Qof, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Lamed, .He],
    [.Kaf, .Nun, .PeFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 31 ∧ verseTotal .Hebrew v1_207 = 1835 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:2 (Pym 29, 1515). -/
def v1_208 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Pe, .Tsadi, .Vav, .Ayin],
    [.Dalet, .Kaf, .Alef],
    [.Vav, .Kaf, .Resh, .Vav, .Tav],
    [.Shin, .Pe, .Kaf, .He],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 29 ∧ verseTotal .Hebrew v1_208 = 1515 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:3 (Pym 42, 1580). -/
def v1_209 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Mem, .Mem, .Zayin, .Resh],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Vav],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 42 ∧ verseTotal .Hebrew v1_209 = 1580 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:4 (Pym 56, 1793). -/
def v1_210 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Ayin, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .Vav, .Alef, .Bet, .Yod],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Ayin, .Shin, .Yod, .Resh, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 56 ∧ verseTotal .Hebrew v1_210 = 1793 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:5 (Pym 84, 6338). -/
def v1_211 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Qof, .Dalet, .Mem, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Lamed, .Het, .MemFinal],
    [.Vav, .Bet, .Mem, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Shin, .Kaf, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.Mem, .Pe, .Tav, .Vav, .Resh],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Lamed, .Qof, .Lamed, .Lamed, .KafFinal]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 84 ∧ verseTotal .Hebrew v1_211 = 6338 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:6 (Pym 68, 1991). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Qof, .Lamed, .Lamed, .He],
    [.Lamed, .Bet, .Resh, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .He, .Bet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 68 ∧ verseTotal .Hebrew v1_212 = 1991 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:7 (Pym 26, 2108). -/
def v1_213 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Dalet, .Resh, .Shin],
    [.Shin, .Lamed, .Mem, .MemFinal],
    [.Vav, .Tet, .Bet, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 26 ∧ verseTotal .Hebrew v1_213 = 2108 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:8 (Pym 42, 3239). -/
def v1_214 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Tav, .Ayin, .Bet],
    [.Alef, .Dalet, .Mem, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Het, .Yod, .KafFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Tav, .Ayin, .Bet],
    [.Mem, .Tsadi, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Gimel, .Resh],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 42 ∧ verseTotal .Hebrew v1_214 = 3239 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:9 (Pym 37, 1845). -/
def v1_215 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Dalet, .Vav, .Resh],
    [.Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Yod, .Bet, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Qof, .He, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 37 ∧ verseTotal .Hebrew v1_215 = 1845 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:10 (Pym 30, 2329). -/
def v1_216 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Tsadi, .Alef],
    [.Mem, .Het, .Nun, .He],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Nun, .Shin, .Mem, .Resh, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Resh, .Ayin]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 30 ∧ verseTotal .Hebrew v1_216 = 2329 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:11 (Pym 62, 2619). -/
def v1_217 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Qof, .Resh, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 62 ∧ verseTotal .Hebrew v1_217 = 2619 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:12 (Pym 41, 2516). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Yod, .Resh, .Het, .TsadiFinal],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 41 ∧ verseTotal .Hebrew v1_218 = 2516 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:13 (Pym 29, 1723). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Tsadi, .Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Het, .Vav, .TsadiFinal]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 29 ∧ verseTotal .Hebrew v1_219 = 1723 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:14 (Pym 51, 4744). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Dalet],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Zayin, .Nun, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Shin, .Bet, .Tav, .KafFinal],
    [.Het, .Vav, .TsadiFinal],
    [.Vav, .Het, .Pe, .Resh, .Tav, .He],
    [.Bet, .He],
    [.Vav, .Shin, .Bet, .Tav],
    [.Vav, .Kaf, .Samekh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Tsadi, .Alef, .Tav, .KafFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 51 ∧ verseTotal .Hebrew v1_220 = 4744 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:15 (Pym 82, 4601). -/
def v1_221 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.Mem, .Het, .Nun, .KafFinal],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Tav, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Het, .Nun, .Yod, .KafFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .KafFinal],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Shin, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .KafFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 82 ∧ verseTotal .Hebrew v1_221 = 4601 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:16 (Pym 36, 1845). -/
def v1_222 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Gimel, .Yod, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Tsadi, .Lamed],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 36 ∧ verseTotal .Hebrew v1_222 = 1845 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:17 (Pym 45, 2888). -/
def v1_223 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Bet, .Alef, .Het, .Dalet],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Bet, .Tet, .Vav, .Bet],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Nun, .Nun, .Vav]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 45 ∧ verseTotal .Hebrew v1_223 = 2888 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:18 (Pym 39, 3013). -/
def v1_224 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Qof, .Dalet, .Shin],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 39 ∧ verseTotal .Hebrew v1_224 = 3013 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:19 (Pym 63, 3615). -/
def v1_225 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Nun, .NunFinal],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Mem, .Het, .Yod, .Resh],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Nun, .Dalet, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 63 ∧ verseTotal .Hebrew v1_225 = 3615 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:20 (Pym 37, 3238). -/
def v1_226 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .KafFinal],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.Nun, .Shin, .KafFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Nun, .Shin, .KafFinal],
    [.Alef, .Kaf, .Lamed],
    [.Nun, .Shin, .KafFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .KafFinal]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 37 ∧ verseTotal .Hebrew v1_226 = 3238 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:21 (Pym 71, 5460). -/
def v1_227 : VerseOf .Hebrew := [
    [.Lamed, .Nun, .Kaf, .Resh, .Yod],
    [.Tav, .Shin, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Yod, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 71 ∧ verseTotal .Hebrew v1_227 = 5460 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:22 (Pym 62, 3488). -/
def v1_228 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Dalet, .Resh],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Het, .Resh],
    [.Lamed, .Shin, .Lamed, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Dalet, .Resh, .Shin],
    [.Yod, .Dalet, .Resh, .Shin, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Vav, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Het, .Tet, .Alef]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 62 ∧ verseTotal .Hebrew v1_228 = 3488 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:23 (Pym 22, 863). -/
def v1_229 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Tav, .Het, .Dalet, .Lamed],
    [.Lamed, .Nun, .Dalet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Het, .Tet, .Alef]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 22 ∧ verseTotal .Hebrew v1_229 = 863 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:24 (Pym 51, 5250). -/
def v1_230 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Tsadi, .Alef],
    [.Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Tav, .Shin, .Mem, .Resh],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Dalet, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Bet, .Pe, .Yod, .KafFinal]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 51 ∧ verseTotal .Hebrew v1_230 = 5250 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:25 (Pym 43, 3474). -/
def v1_231 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef],
    [.Bet, .Kaf, .Resh, .MemFinal],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Ayin, .Nun, .Bet, .Yod, .MemFinal],
    [.Kaf, .Nun, .Pe, .Shin, .KafFinal],
    [.Shin, .Bet, .Ayin, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Tav, .NunFinal]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 43 ∧ verseTotal .Hebrew v1_231 = 3474 := ⟨rfl, rfl⟩

/-- Deuteronomy 23:26 (Pym 45, 4461). -/
def v1_232 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Alef],
    [.Bet, .Qof, .Mem, .Tav],
    [.Resh, .Ayin, .KafFinal],
    [.Vav, .Qof, .Tet, .Pe, .Tav],
    [.Mem, .Lamed, .Yod, .Lamed, .Tav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Het, .Resh, .Mem, .Shin],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Yod, .PeFinal],
    [.Ayin, .Lamed],
    [.Qof, .Mem, .Tav],
    [.Resh, .Ayin, .KafFinal]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 45 ∧ verseTotal .Hebrew v1_232 = 4461 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:1 (Pym 82, 5930). -/
def v1_233 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .He],
    [.Vav, .Bet, .Ayin, .Lamed, .He],
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Tsadi, .Alef],
    [.Bet, .He],
    [.Ayin, .Resh, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Lamed, .He],
    [.Samekh, .Pe, .Resh],
    [.Kaf, .Resh, .Yod, .Tav, .Tav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Shin, .Lamed, .Het, .He],
    [.Mem, .Bet, .Yod, .Tav, .Vav]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 82 ∧ verseTotal .Hebrew v1_233 = 5930 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:2 (Pym 27, 1612). -/
def v1_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .He],
    [.Mem, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .He, .Lamed, .Kaf, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 27 ∧ verseTotal .Hebrew v1_234 = 1612 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:3 (Pym 78, 6210). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Nun, .Alef, .He],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Lamed, .He],
    [.Samekh, .Pe, .Resh],
    [.Kaf, .Resh, .Yod, .Tav, .Tav],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet, .He],
    [.Vav, .Shin, .Lamed, .Het, .He],
    [.Mem, .Bet, .Yod, .Tav, .Vav],
    [.Alef, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Vav, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Alef, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 78 ∧ verseTotal .Hebrew v1_235 = 6210 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:4 (Pym 108, 7213). -/
def v1_236 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Bet, .Ayin, .Lamed, .He],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .He],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Lamed, .Qof, .Het, .Tav, .He],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Tet, .Mem, .Alef, .He],
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Tet, .Yod, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 108 ∧ verseTotal .Hebrew v1_236 = 7213 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:5 (Pym 75, 5533). -/
def v1_237 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Qof, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .He],
    [.Het, .Dalet, .Shin, .He],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Bet, .Tsadi, .Bet, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Nun, .Qof, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Shin, .Nun, .He],
    [.Alef, .Het, .Tav],
    [.Vav, .Shin, .Mem, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 75 ∧ verseTotal .Hebrew v1_237 = 5533 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:6 (Pym 25, 1079). -/
def v1_238 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Het, .Bet, .Lamed],
    [.Resh, .Het, .Yod, .MemFinal],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Pe, .Shin],
    [.He, .Vav, .Alef],
    [.Het, .Bet, .Lamed]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 25 ∧ verseTotal .Hebrew v1_238 = 1079 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:7 (Pym 66, 4514). -/
def v1_239 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Nun, .Bet],
    [.Nun, .Pe, .Shin],
    [.Mem, .Alef, .Het, .Yod, .Vav],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Tav, .Ayin, .Mem, .Resh],
    [.Bet, .Vav],
    [.Vav, .Mem, .Kaf, .Resh, .Vav],
    [.Vav, .Mem, .Tav],
    [.He, .Gimel, .Nun, .Bet],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Bet, .Ayin, .Resh, .Tav],
    [.He, .Resh, .Ayin],
    [.Mem, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 66 ∧ verseTotal .Hebrew v1_239 = 4514 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:8 (Pym 70, 7156). -/
def v1_240 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Resh],
    [.Bet, .Nun, .Gimel, .Ayin],
    [.He, .Tsadi, .Resh, .Ayin, .Tav],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Resh, .Vav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .MemFinal],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 70 ∧ verseTotal .Hebrew v1_240 = 7156 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:9 (Pym 42, 3121). -/
def v1_241 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Mem, .Resh, .Yod, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 42 ∧ verseTotal .Hebrew v1_241 = 3121 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:10 (Pym 37, 2941). -/
def v1_242 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .He],
    [.Bet, .Resh, .Ayin, .KafFinal],
    [.Mem, .Shin, .Alef, .Tav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Ayin, .Bet, .Tet],
    [.Ayin, .Bet, .Tet, .Vav]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 37 ∧ verseTotal .Hebrew v1_242 = 2941 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:11 (Pym 45, 2997). -/
def v1_243 : VerseOf .Hebrew := [
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Nun, .Shin, .He],
    [.Bet, .Vav],
    [.Yod, .Vav, .Tsadi, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Vav, .Tet],
    [.He, .Het, .Vav, .Tsadi, .He]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 45 ∧ verseTotal .Hebrew v1_243 = 2997 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:12 (Pym 23, 1342). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Bet],
    [.Bet, .Ayin, .Bet, .Tet, .Vav]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 23 ∧ verseTotal .Hebrew v1_244 = 1342 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:13 (Pym 62, 4507). -/
def v1_245 : VerseOf .Hebrew := [
    [.He, .Shin, .Bet],
    [.Tav, .Shin, .Yod, .Bet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Vav, .Tet],
    [.Kaf, .Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Shin, .Kaf, .Bet],
    [.Bet, .Shin, .Lamed, .Mem, .Tav, .Vav],
    [.Vav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Tav, .He, .Yod, .He],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 62 ∧ verseTotal .Hebrew v1_245 = 4507 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:14 (Pym 44, 3401). -/
def v1_246 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Qof],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Yod, .Vav, .NunFinal],
    [.Mem, .Alef, .Het, .Yod, .KafFinal],
    [.Alef, .Vav],
    [.Mem, .Gimel, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 44 ∧ verseTotal .Hebrew v1_246 = 3401 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:15 (Pym 78, 4673). -/
def v1_247 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .Mem, .Vav],
    [.Tav, .Tav, .NunFinal],
    [.Shin, .Kaf, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Shin, .Mem, .Shin],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Lamed, .Yod, .Vav],
    [.He, .Vav, .Alef],
    [.Nun, .Shin, .Alef],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .KafFinal],
    [.Het, .Tet, .Alef]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 78 ∧ verseTotal .Hebrew v1_247 = 4673 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:16 (Pym 48, 3013). -/
def v1_248 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Vav, .Tav],
    [.Alef, .Yod, .Shin],
    [.Bet, .Het, .Tet, .Alef, .Vav],
    [.Yod, .Vav, .Mem, .Tav, .Vav]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 48 ∧ verseTotal .Hebrew v1_248 = 3013 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:17 (Pym 30, 2145). -/
def v1_249 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Tet, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Gimel, .Resh],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Bet, .Lamed],
    [.Bet, .Gimel, .Dalet],
    [.Alef, .Lamed, .Mem, .Nun, .He]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 30 ∧ verseTotal .Hebrew v1_249 = 2145 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:18 (Pym 63, 3980). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Dalet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 63 ∧ verseTotal .Hebrew v1_250 = 3980 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:19 (Pym 86, 6160). -/
def v1_251 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Qof, .Tsadi, .Resh],
    [.Qof, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Bet, .Shin, .Dalet, .KafFinal],
    [.Vav, .Shin, .Kaf, .Het, .Tav],
    [.Ayin, .Mem, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Lamed, .Qof, .Het, .Tav, .Vav],
    [.Lamed, .Gimel, .Resh],
    [.Lamed, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 86 ∧ verseTotal .Hebrew v1_251 = 6160 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:20 (Pym 40, 2748). -/
def v1_252 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Het, .Bet, .Tet],
    [.Zayin, .Yod, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Alef, .Resh],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Gimel, .Resh],
    [.Lamed, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 40 ∧ verseTotal .Hebrew v1_252 = 2748 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:21 (Pym 41, 2719). -/
def v1_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Tsadi, .Resh],
    [.Kaf, .Resh, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Ayin, .Vav, .Lamed, .Lamed],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Gimel, .Resh],
    [.Lamed, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 41 ∧ verseTotal .Hebrew v1_253 = 2719 := ⟨rfl, rfl⟩

/-- Deuteronomy 24:22 (Pym 49, 3679). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Kaf, .Resh, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.He, .Yod, .Yod, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 49 ∧ verseTotal .Hebrew v1_254 = 3679 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:1 (Pym 62, 4410). -/
def v1_255 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .He, .Yod, .He],
    [.Resh, .Yod, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Gimel, .Shin, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Shin, .Pe, .Tet, .Vav, .MemFinal],
    [.Vav, .He, .Tsadi, .Dalet, .Yod, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Tsadi, .Dalet, .Yod, .Qof],
    [.Vav, .He, .Resh, .Shin, .Yod, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Resh, .Shin, .Ayin]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 62 ∧ verseTotal .Hebrew v1_255 = 4410 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:2 (Pym 49, 3266). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Bet, .NunFinal],
    [.He, .Kaf, .Vav, .Tav],
    [.He, .Resh, .Shin, .Ayin],
    [.Vav, .He, .Pe, .Yod, .Lamed, .Vav],
    [.He, .Shin, .Pe, .Tet],
    [.Vav, .He, .Kaf, .He, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Kaf, .Dalet, .Yod],
    [.Resh, .Shin, .Ayin, .Tav, .Vav],
    [.Bet, .Mem, .Samekh, .Pe, .Resh]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 49 ∧ verseTotal .Hebrew v1_256 = 3266 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:3 (Pym 53, 2179). -/
def v1_257 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Yod, .Kaf, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Pe, .NunFinal],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Kaf, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Lamed, .He],
    [.Mem, .Kaf, .He],
    [.Resh, .Bet, .He],
    [.Vav, .Nun, .Qof, .Lamed, .He],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 53 ∧ verseTotal .Hebrew v1_257 = 2179 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:4 (Pym 14, 1367). -/
def v1_258 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Het, .Samekh, .MemFinal],
    [.Shin, .Vav, .Resh],
    [.Bet, .Dalet, .Yod, .Shin, .Vav]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 14 ∧ verseTotal .Hebrew v1_258 = 1367 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:5 (Pym 81, 4162). -/
def v1_259 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Vav],
    [.Alef, .Het, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Vav, .Mem, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Alef, .Shin, .Tav],
    [.He, .Mem, .Tav],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Zayin, .Resh],
    [.Yod, .Bet, .Mem, .He],
    [.Yod, .Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Qof, .Het, .He],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Bet, .Mem, .He]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 81 ∧ verseTotal .Hebrew v1_259 = 4162 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:6 (Pym 46, 3287). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Bet, .Kaf, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Dalet],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .MemFinal],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Mem, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Het, .He],
    [.Shin, .Mem, .Vav],
    [.Mem, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 46 ∧ verseTotal .Hebrew v1_260 = 3287 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:7 (Pym 87, 5410). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Yod, .Bet, .Mem, .Tav, .Vav],
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Yod, .Bet, .Mem, .Tav, .Vav],
    [.He, .Shin, .Ayin, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Bet, .Mem, .Yod],
    [.Lamed, .He, .Qof, .Yod, .MemFinal],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Alef, .Bet, .He],
    [.Yod, .Bet, .Mem, .Yod]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 87 ∧ verseTotal .Hebrew v1_261 = 5410 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:8 (Pym 44, 2596). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Zayin, .Qof, .Nun, .Yod],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Dalet, .Bet, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Mem, .Dalet],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Het, .Pe, .Tsadi, .Tav, .Yod],
    [.Lamed, .Qof, .Het, .Tav, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 44 ∧ verseTotal .Hebrew v1_262 = 2596 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:9 (Pym 90, 5385). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Gimel, .Shin, .He],
    [.Yod, .Bet, .Mem, .Tav, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.He, .Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Vav, .Het, .Lamed, .Tsadi, .He],
    [.Nun, .Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.Vav, .Yod, .Resh, .Qof, .He],
    [.Bet, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Nun, .Tav, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .Vav]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 90 ∧ verseTotal .Hebrew v1_263 = 5385 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:10 (Pym 25, 1947). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Het, .Lamed, .Vav, .TsadiFinal],
    [.He, .Nun, .Ayin, .Lamed]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 25 ∧ verseTotal .Hebrew v1_264 = 1947 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:11 (Pym 74, 3865). -/
def v1_265 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Nun, .Tsadi, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Qof, .Resh, .Bet, .He],
    [.Alef, .Shin, .Tav],
    [.He, .Alef, .Het, .Dalet],
    [.Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav],
    [.Alef, .Yod, .Shin, .He],
    [.Mem, .Yod, .Dalet],
    [.Mem, .Kaf, .He, .Vav],
    [.Vav, .Shin, .Lamed, .Het, .He],
    [.Yod, .Dalet, .He],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .He],
    [.Bet, .Mem, .Bet, .Shin, .Yod, .Vav]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 74 ∧ verseTotal .Hebrew v1_265 = 3865 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:12 (Pym 20, 1762). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Tsadi, .Tav, .He],
    [.Alef, .Tav],
    [.Kaf, .Pe, .He],
    [.Lamed, .Alef],
    [.Tav, .Het, .Vav, .Samekh],
    [.Ayin, .Yod, .Nun, .KafFinal]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 20 ∧ verseTotal .Hebrew v1_266 = 1762 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:13 (Pym 30, 553). -/
def v1_267 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Yod, .Samekh, .KafFinal],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Alef, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Qof, .Tet, .Nun, .He]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 30 ∧ verseTotal .Hebrew v1_267 = 553 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:14 (Pym 32, 961). -/
def v1_268 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .KafFinal],
    [.Alef, .Yod, .Pe, .He],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Qof, .Tet, .Nun, .He]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 32 ∧ verseTotal .Hebrew v1_268 = 961 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:15 (Pym 73, 3274). -/
def v1_269 : VerseOf .Hebrew := [
    [.Alef, .Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tsadi, .Dalet, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Pe, .He],
    [.Shin, .Lamed, .Mem, .He],
    [.Vav, .Tsadi, .Dalet, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Alef, .Resh, .Yod, .Kaf, .Vav],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 73 ∧ verseTotal .Hebrew v1_269 = 3274 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:16 (Pym 32, 1992). -/
def v1_270 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Alef, .Lamed, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Shin, .He],
    [.Ayin, .Vav, .Lamed]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 32 ∧ verseTotal .Hebrew v1_270 = 1992 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:17 (Pym 34, 2999). -/
def v1_271 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 34 ∧ verseTotal .Hebrew v1_271 = 2999 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:18 (Pym 53, 2871). -/
def v1_272 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Yod, .Zayin, .Nun, .Bet],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Nun, .Het, .Shin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Ayin, .Yod, .PeFinal],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 53 ∧ verseTotal .Hebrew v1_272 = 2871 := ⟨rfl, rfl⟩

/-- Deuteronomy 25:19 (Pym 91, 6277). -/
def v1_273 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .He, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He],
    [.Tav, .Mem, .Het, .He],
    [.Alef, .Tav],
    [.Zayin, .Kaf, .Resh],
    [.Ayin, .Mem, .Lamed, .Qof],
    [.Mem, .Tav, .Het, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Kaf, .Het]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 91 ∧ verseTotal .Hebrew v1_273 = 6277 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:1 (Pym 50, 3674). -/
def v1_274 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Bet, .He]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 50 ∧ verseTotal .Hebrew v1_274 = 3674 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:2 (Pym 95, 7688). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Mem, .Resh, .Alef, .Shin, .Yod, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Yod, .Alef],
    [.Mem, .Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .Tav],
    [.Bet, .Tet, .Nun, .Alef],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Kaf, .NunFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .MemFinal]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 95 ∧ verseTotal .Hebrew v1_275 = 7688 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:3 (Pym 89, 5636). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Gimel, .Dalet, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 89 ∧ verseTotal .Hebrew v1_276 = 5636 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:4 (Pym 39, 767). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het],
    [.He, .Kaf, .He, .NunFinal],
    [.He, .Tet, .Nun, .Alef],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Nun, .Yod, .Het, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 39 ∧ verseTotal .Hebrew v1_277 = 767 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:5 (Pym 77, 4328). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Yod, .Tav],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Resh, .Mem, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Alef, .Bet, .Yod],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Vav, .Yod, .Gimel, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Mem, .Tav, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Resh, .Bet]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 77 ∧ verseTotal .Hebrew v1_278 = 4328 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:6 (Pym 39, 2456). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin, .Vav],
    [.Alef, .Tav, .Nun, .Vav],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Nun, .Vav, .Nun, .Vav],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Ayin, .Bet, .Dalet, .He],
    [.Qof, .Shin, .He]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 39 ∧ verseTotal .Hebrew v1_279 = 2456 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:7 (Pym 63, 3925). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tsadi, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Qof, .Lamed, .Nun, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Lamed, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Het, .Tsadi, .Nun, .Vav]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 63 ∧ verseTotal .Hebrew v1_280 = 3925 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:8 (Pym 55, 2795). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Mem, .Resh, .Alef],
    [.Gimel, .Dalet, .Lamed],
    [.Vav, .Bet, .Alef, .Tav, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Pe, .Tav, .Yod, .MemFinal]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 55 ∧ verseTotal .Hebrew v1_281 = 2795 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:9 (Pym 46, 3028). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Nun, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 46 ∧ verseTotal .Hebrew v1_282 = 3028 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:10 (Pym 80, 6172). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Yod, .Tav],
    [.Pe, .Resh, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Nun, .Het, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Shin, .Tav, .Het, .Vav, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 80 ∧ verseTotal .Hebrew v1_283 = 6172 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:11 (Pym 55, 3941). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Vav, .He, .Lamed, .Vav, .Yod],
    [.Vav, .He, .Gimel, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 55 ∧ verseTotal .Hebrew v1_284 = 3941 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:12 (Pym 82, 8609). -/
def v1_285 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Kaf, .Lamed, .He],
    [.Lamed, .Ayin, .Shin, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .Resh],
    [.Tav, .Bet, .Vav, .Alef, .Tav, .KafFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Tav],
    [.Shin, .Nun, .Tav],
    [.He, .Mem, .Ayin, .Shin, .Resh],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Lamed, .Vav, .Yod],
    [.Lamed, .Gimel, .Resh],
    [.Lamed, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .Vav],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Vav]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 82 ∧ verseTotal .Hebrew v1_285 = 8609 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:13 (Pym 100, 8172). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Ayin, .Resh, .Tav, .Yod],
    [.He, .Qof, .Dalet, .Shin],
    [.Mem, .NunFinal],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Lamed, .Vav, .Yod],
    [.Vav, .Lamed, .Gimel, .Resh],
    [.Lamed, .Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Tsadi, .Vav, .Tav, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Kaf, .Het, .Tav, .Yod]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 100 ∧ verseTotal .Hebrew v1_286 = 8172 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:14 (Pym 79, 6058). -/
def v1_287 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .Yod],
    [.Bet, .Alef, .Nun, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Ayin, .Resh, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Bet, .Tet, .Mem, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .Vav],
    [.Lamed, .Mem, .Tav],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Nun, .Yod]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 79 ∧ verseTotal .Hebrew v1_287 = 6058 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:15 (Pym 85, 8114). -/
def v1_288 : VerseOf .Hebrew := [
    [.He, .Shin, .Qof, .Yod, .Pe, .He],
    [.Mem, .Mem, .Ayin, .Vav, .NunFinal],
    [.Qof, .Dalet, .Shin, .KafFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .He],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 85 ∧ verseTotal .Hebrew v1_288 = 8114 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:16 (Pym 75, 5421). -/
def v1_289 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.He, .Het, .Qof, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 75 ∧ verseTotal .Hebrew v1_289 = 5421 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:17 (Pym 71, 4772). -/
def v1_290 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Alef, .Mem, .Resh, .Tav],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Het, .Qof, .Yod, .Vav],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Mem, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Vav, .Lamed, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Vav]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 71 ∧ verseTotal .Hebrew v1_290 = 4772 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:18 (Pym 51, 3049). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Alef, .Mem, .Yod, .Resh, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Samekh, .Gimel, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Shin, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 51 ∧ verseTotal .Hebrew v1_291 = 3049 := ⟨rfl, rfl⟩

/-- Deuteronomy 26:19 (Pym 69, 5909). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Tav, .Tav, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Tav, .He, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .MemFinal],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Vav, .Lamed, .He, .Yod, .Tav, .KafFinal],
    [.Ayin, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 69 ∧ verseTotal .Hebrew v1_292 = 5909 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:1 (Pym 57, 4340). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 57 ∧ verseTotal .Hebrew v1_293 = 4340 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:2 (Pym 74, 6017). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Qof, .Mem, .Tav],
    [.Lamed, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Shin, .Dalet, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Shin, .Yod, .Dalet]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 74 ∧ verseTotal .Hebrew v1_294 = 6017 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:3 (Pym 100, 7881). -/
def v1_295 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Bet, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Ayin, .Bet, .Resh, .KafFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 100 ∧ verseTotal .Hebrew v1_295 = 7881 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:4 (Pym 72, 5173). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Tav, .Qof, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .He, .Resh],
    [.Ayin, .Yod, .Bet, .Lamed],
    [.Vav, .Shin, .Dalet, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Shin, .Yod, .Dalet]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 72 ∧ verseTotal .Hebrew v1_296 = 5173 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:5 (Pym 45, 2112). -/
def v1_297 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod, .Tav],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Yod, .PeFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 45 ∧ verseTotal .Hebrew v1_297 = 2112 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:6 (Pym 53, 3151). -/
def v1_298 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Tav, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Vav, .Lamed, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 53 ∧ verseTotal .Hebrew v1_298 = 3151 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:7 (Pym 35, 2656). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Bet, .Het, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Shin, .MemFinal],
    [.Vav, .Shin, .Mem, .Het, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 35 ∧ verseTotal .Hebrew v1_299 = 2656 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:8 (Pym 37, 2961). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Tav, .Bet, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Resh],
    [.He, .Yod, .Tet, .Bet]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 37 ∧ verseTotal .Hebrew v1_300 = 2961 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:9 (Pym 71, 3944). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Mem, .Shin, .He],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Samekh, .Kaf, .Tav],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Ayin, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 71 ∧ verseTotal .Hebrew v1_301 = 3944 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:10 (Pym 52, 4105). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Qof, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 52 ∧ verseTotal .Hebrew v1_302 = 4105 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:11 (Pym 24, 1319). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 24 ∧ verseTotal .Hebrew v1_303 = 1319 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:12 (Pym 71, 4213). -/
def v1_304 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Resh],
    [.Gimel, .Resh, .Zayin, .Yod, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav, .NunFinal],
    [.Vav, .Lamed, .Vav, .Yod],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Shin, .Kaf, .Resh],
    [.Vav, .Yod, .Vav, .Samekh, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 71 ∧ verseTotal .Hebrew v1_304 = 4213 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:13 (Pym 48, 2265). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Qof, .Lamed, .Lamed, .He],
    [.Bet, .He, .Resh],
    [.Ayin, .Yod, .Bet, .Lamed],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Gimel, .Dalet],
    [.Vav, .Alef, .Shin, .Resh],
    [.Vav, .Zayin, .Bet, .Vav, .Lamed, .NunFinal],
    [.Dalet, .NunFinal],
    [.Vav, .Nun, .Pe, .Tav, .Lamed, .Yod]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 48 ∧ verseTotal .Hebrew v1_305 = 2265 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:14 (Pym 31, 1785). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Nun, .Vav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.Resh, .MemFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 31 ∧ verseTotal .Hebrew v1_306 = 1785 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:15 (Pym 66, 5410). -/
def v1_307 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Pe, .Samekh, .Lamed],
    [.Vav, .Mem, .Samekh, .Kaf, .He],
    [.Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod],
    [.Het, .Resh, .Shin],
    [.Vav, .Shin, .MemFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Vav, .Ayin, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 66 ∧ verseTotal .Hebrew v1_307 = 5410 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:16 (Pym 28, 1157). -/
def v1_308 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Mem, .Qof, .Lamed, .He],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 28 ∧ verseTotal .Hebrew v1_308 = 1157 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:17 (Pym 28, 1345). -/
def v1_309 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Mem, .Samekh, .Yod, .Gimel],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 28 ∧ verseTotal .Hebrew v1_309 = 1345 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:18 (Pym 27, 1760). -/
def v1_310 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Mem, .Shin, .Gimel, .He],
    [.Ayin, .Vav, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 27 ∧ verseTotal .Hebrew v1_310 = 1760 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:19 (Pym 35, 2184). -/
def v1_311 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Mem, .Tet, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Gimel, .Resh],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 35 ∧ verseTotal .Hebrew v1_311 = 2184 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:20 (Pym 40, 2299). -/
def v1_312 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Lamed, .He],
    [.Kaf, .Nun, .PeFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 40 ∧ verseTotal .Hebrew v1_312 = 2299 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:21 (Pym 27, 1444). -/
def v1_313 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Kaf, .Lamed],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 27 ∧ verseTotal .Hebrew v1_313 = 1444 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:22 (Pym 38, 2634). -/
def v1_314 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Alef, .Het, .Tav, .Vav],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Vav],
    [.Bet, .Tav],
    [.Alef, .Mem, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 38 ∧ verseTotal .Hebrew v1_314 = 2634 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:23 (Pym 26, 2206). -/
def v1_315 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .MemFinal],
    [.Het, .Tav, .Nun, .Tav, .Vav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 26 ∧ verseTotal .Hebrew v1_315 = 2206 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:24 (Pym 27, 1918). -/
def v1_316 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Mem, .Kaf, .He],
    [.Resh, .Ayin, .He, .Vav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 27 ∧ verseTotal .Hebrew v1_316 = 1918 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:25 (Pym 35, 2455). -/
def v1_317 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Lamed, .Qof, .Het],
    [.Shin, .Het, .Dalet],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Nun, .Pe, .Shin],
    [.Dalet, .MemFinal],
    [.Nun, .Qof, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 35 ∧ verseTotal .Hebrew v1_317 = 2455 := ⟨rfl, rfl⟩

/-- Deuteronomy 27:26 (Pym 49, 4501). -/
def v1_318 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Mem, .NunFinal]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 49 ∧ verseTotal .Hebrew v1_318 = 4501 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:1 (Pym 92, 5960). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 92 ∧ verseTotal .Hebrew v1_319 = 5960 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:2 (Pym 45, 2283). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Shin, .Yod, .Gimel, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 45 ∧ verseTotal .Hebrew v1_320 = 2283 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:3 (Pym 23, 1867). -/
def v1_321 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 23 ∧ verseTotal .Hebrew v1_321 = 1867 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:4 (Pym 48, 4310). -/
def v1_322 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Shin, .Gimel, .Resh],
    [.Alef, .Lamed, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Tsadi, .Alef, .Nun, .KafFinal]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 48 ∧ verseTotal .Hebrew v1_322 = 4310 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:5 (Pym 15, 1275). -/
def v1_323 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Tet, .Nun, .Alef, .KafFinal],
    [.Vav, .Mem, .Shin, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 15 ∧ verseTotal .Hebrew v1_323 = 1275 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:6 (Pym 24, 1812). -/
def v1_324 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Bet, .Alef, .KafFinal],
    [.Vav, .Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Tsadi, .Alef, .Tav, .KafFinal]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 24 ∧ verseTotal .Hebrew v1_324 = 1812 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:7 (Pym 69, 3016). -/
def v1_325 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.He, .Qof, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Nun, .Gimel, .Pe, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Bet, .Shin, .Bet, .Ayin, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Yod, .Nun, .Vav, .Samekh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 69 ∧ verseTotal .Hebrew v1_325 = 3016 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:8 (Pym 60, 3473). -/
def v1_326 : VerseOf .Hebrew := [
    [.Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Bet, .Alef, .Samekh, .Mem, .Yod, .KafFinal],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 60 ∧ verseTotal .Hebrew v1_326 = 3473 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:9 (Pym 60, 4487). -/
def v1_327 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Yod, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Qof, .Dalet, .Vav, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav],
    [.Bet, .Dalet, .Resh, .Kaf, .Yod, .Vav]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 60 ∧ verseTotal .Hebrew v1_327 = 4487 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:10 (Pym 37, 1879). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Qof, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Mem, .KafFinal]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 37 ∧ verseTotal .Hebrew v1_328 = 1879 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:11 (Pym 72, 5063). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Tav, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Bet, .Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Bet, .Pe, .Resh, .Yod],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Bet, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .KafFinal]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 72 ∧ verseTotal .Hebrew v1_329 = 5063 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:12 (Pym 82, 6774). -/
def v1_330 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Tav, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Tsadi, .Resh, .Vav],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Mem, .Tet, .Resh],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Bet, .Ayin, .Tav, .Vav],
    [.Vav, .Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .He, .Lamed, .Vav, .Yod, .Tav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Vav, .He]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 82 ∧ verseTotal .Hebrew v1_330 = 6774 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:13 (Pym 89, 6336). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Zayin, .Nun, .Bet],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Resh, .Qof],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Mem, .Tet, .He],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Vav, .Lamed, .Ayin, .Shin, .Vav, .Tav]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 89 ∧ verseTotal .Hebrew v1_331 = 6336 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:14 (Pym 68, 3982). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 68 ∧ verseTotal .Hebrew v1_332 = 3982 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:15 (Pym 92, 6003). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Tsadi, .Vav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Qof, .Lamed, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Shin, .Yod, .Gimel, .Vav, .KafFinal]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 92 ∧ verseTotal .Hebrew v1_333 = 6003 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:16 (Pym 23, 2225). -/
def v1_334 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Shin, .Dalet, .He]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 23 ∧ verseTotal .Hebrew v1_334 = 2225 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:17 (Pym 15, 1454). -/
def v1_335 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Tet, .Nun, .Alef, .KafFinal],
    [.Vav, .Mem, .Shin, .Alef, .Resh, .Tav, .KafFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 15 ∧ verseTotal .Hebrew v1_335 = 1454 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:18 (Pym 39, 3726). -/
def v1_336 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Shin, .Gimel, .Resh],
    [.Alef, .Lamed, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Tsadi, .Alef, .Nun, .KafFinal]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 39 ∧ verseTotal .Hebrew v1_336 = 3726 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:19 (Pym 24, 2170). -/
def v1_337 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Bet, .Alef, .KafFinal],
    [.Vav, .Alef, .Resh, .Vav, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Tsadi, .Alef, .Tav, .KafFinal]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 24 ∧ verseTotal .Hebrew v1_337 = 2170 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:20 (Pym 89, 6900). -/
def v1_338 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Resh, .He],
    [.Alef, .Tav],
    [.He, .Mem, .He, .Vav, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Gimel, .Ayin, .Resh, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Bet, .Dalet, .KafFinal],
    [.Mem, .He, .Resh],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Zayin, .Bet, .Tav, .Nun, .Yod]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 89 ∧ verseTotal .Hebrew v1_338 = 6900 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:21 (Pym 49, 4112). -/
def v1_339 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Bet, .Qof],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Tav, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 49 ∧ verseTotal .Hebrew v1_339 = 4112 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:22 (Pym 62, 3814). -/
def v1_340 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Het, .Pe, .Tav],
    [.Vav, .Bet, .Qof, .Dalet, .Het, .Tav],
    [.Vav, .Bet, .Dalet, .Lamed, .Qof, .Tav],
    [.Vav, .Bet, .Het, .Resh, .Het, .Resh],
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Shin, .Dalet, .Pe, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Resh, .Qof, .Vav, .NunFinal],
    [.Vav, .Resh, .Dalet, .Pe, .Vav, .KafFinal],
    [.Ayin, .Dalet],
    [.Alef, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 62 ∧ verseTotal .Hebrew v1_340 = 3814 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:23 (Pym 38, 4157). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Shin, .Mem, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .KafFinal],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Het, .Tav, .Yod, .KafFinal],
    [.Bet, .Resh, .Zayin, .Lamed]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 38 ∧ verseTotal .Hebrew v1_341 = 4157 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:24 (Pym 44, 3178). -/
def v1_342 : VerseOf .Hebrew := [
    [.Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Tet, .Resh],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Bet, .Qof],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Yod, .Resh, .Dalet],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 44 ∧ verseTotal .Hebrew v1_342 = 3178 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:25 (Pym 77, 4441). -/
def v1_343 : VerseOf .Hebrew := [
    [.Yod, .Tav, .Nun, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Gimel, .PeFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Shin, .Bet, .Ayin, .He],
    [.Dalet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Tav, .Nun, .Vav, .Samekh],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Zayin, .Ayin, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 77 ∧ verseTotal .Hebrew v1_343 = 4441 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:26 (Pym 45, 2788). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Bet, .Lamed, .Tav, .KafFinal],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 45 ∧ verseTotal .Hebrew v1_344 = 2788 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:27 (Pym 49, 2862). -/
def v1_345 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Het, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Ayin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Gimel, .Resh, .Bet],
    [.Vav, .Bet, .Het, .Resh, .Samekh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Resh, .Pe, .Alef]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 49 ∧ verseTotal .Hebrew v1_345 = 2862 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:28 (Pym 31, 1395). -/
def v1_346 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Gimel, .Ayin, .Vav, .NunFinal],
    [.Vav, .Bet, .Ayin, .Vav, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Tav, .Mem, .He, .Vav, .NunFinal],
    [.Lamed, .Bet, .Bet]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 31 ∧ verseTotal .Hebrew v1_346 = 1395 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:29 (Pym 79, 5886). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Mem, .Mem, .Shin, .Shin],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Mem, .Shin, .Shin],
    [.He, .Ayin, .Vav, .Resh],
    [.Bet, .Alef, .Pe, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Alef, .KafFinal],
    [.Ayin, .Shin, .Vav, .Qof],
    [.Vav, .Gimel, .Zayin, .Vav, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 79 ∧ verseTotal .Hebrew v1_347 = 5886 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:30 (Pym 50, 5047). -/
def v1_348 : VerseOf .Hebrew := [
    [.Alef, .Shin, .He],
    [.Tav, .Alef, .Resh, .Shin],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Het, .Resh],
    [.Yod, .Shin, .Gimel, .Lamed, .Nun, .He],
    [.Bet, .Yod, .Tav],
    [.Tav, .Bet, .Nun, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Bet, .Vav],
    [.Kaf, .Resh, .MemFinal],
    [.Tav, .Tet, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Lamed, .Lamed, .Nun, .Vav]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 50 ∧ verseTotal .Hebrew v1_348 = 5047 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:31 (Pym 74, 3997). -/
def v1_349 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Resh, .KafFinal],
    [.Tet, .Bet, .Vav, .Het],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Kaf, .Lamed],
    [.Mem, .Mem, .Nun, .Vav],
    [.Het, .Mem, .Resh, .KafFinal],
    [.Gimel, .Zayin, .Vav, .Lamed],
    [.Mem, .Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Lamed, .KafFinal],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Nun, .Tav, .Nun, .Vav, .Tav],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Vav, .Shin, .Yod, .Ayin]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 74 ∧ verseTotal .Hebrew v1_349 = 3997 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:32 (Pym 57, 3063). -/
def v1_350 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Nun, .Tav, .Nun, .Yod, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Vav, .Kaf, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .Alef, .Lamed],
    [.Yod, .Dalet, .KafFinal]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 57 ∧ verseTotal .Hebrew v1_350 = 3063 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:33 (Pym 54, 3865). -/
def v1_351 : VerseOf .Hebrew := [
    [.Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Gimel, .Yod, .Ayin, .KafFinal],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Resh, .Qof],
    [.Ayin, .Shin, .Vav, .Qof],
    [.Vav, .Resh, .Tsadi, .Vav, .TsadiFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 54 ∧ verseTotal .Hebrew v1_351 = 3865 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:34 (Pym 26, 2397). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Mem, .Shin, .Gimel, .Ayin],
    [.Mem, .Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 26 ∧ verseTotal .Hebrew v1_352 = 2397 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:35 (Pym 60, 3664). -/
def v1_353 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Kaf, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Shin, .Het, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Ayin, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Shin, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Resh, .Pe, .Alef],
    [.Mem, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Dalet, .Qof, .Dalet, .KafFinal]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 60 ∧ verseTotal .Hebrew v1_353 = 3664 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:36 (Pym 75, 5508). -/
def v1_354 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Qof, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 75 ∧ verseTotal .Hebrew v1_354 = 5508 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:37 (Pym 43, 2834). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Shin, .Mem, .He],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .Nun, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .He, .Gimel, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .He]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 43 ∧ verseTotal .Hebrew v1_355 = 2834 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:38 (Pym 35, 2373). -/
def v1_356 : VerseOf .Hebrew := [
    [.Zayin, .Resh, .Ayin],
    [.Resh, .Bet],
    [.Tav, .Vav, .Tsadi, .Yod, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Mem, .Ayin, .Tet],
    [.Tav, .Alef, .Samekh, .PeFinal],
    [.Kaf, .Yod],
    [.Yod, .Het, .Samekh, .Lamed, .Nun, .Vav],
    [.He, .Alef, .Resh, .Bet, .He]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 35 ∧ verseTotal .Hebrew v1_356 = 2373 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:39 (Pym 43, 4566). -/
def v1_357 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Tav, .Tet, .Ayin],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Gimel, .Resh],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed, .Nun, .Vav],
    [.He, .Tav, .Lamed, .Ayin, .Tav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 43 ∧ verseTotal .Hebrew v1_357 = 4566 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:40 (Pym 38, 2381). -/
def v1_358 : VerseOf .Hebrew := [
    [.Zayin, .Yod, .Tav, .Yod, .MemFinal],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed, .KafFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Vav, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Lamed],
    [.Zayin, .Yod, .Tav, .KafFinal]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 38 ∧ verseTotal .Hebrew v1_358 = 2381 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:41 (Pym 33, 1544). -/
def v1_359 : VerseOf .Hebrew := [
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Tav, .Vav, .Lamed, .Yod, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Bet, .Shin, .Bet, .Yod]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 33 ∧ verseTotal .Hebrew v1_359 = 1544 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:42 (Pym 23, 1756). -/
def v1_360 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Yod, .Yod, .Resh, .Shin],
    [.He, .Tsadi, .Lamed, .Tsadi, .Lamed]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 23 ∧ verseTotal .Hebrew v1_360 = 1756 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:43 (Pym 40, 2692). -/
def v1_361 : VerseOf .Hebrew := [
    [.He, .Gimel, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Yod, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Mem, .Ayin, .Lamed, .He],
    [.Mem, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Tet, .He],
    [.Mem, .Tet, .He]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 40 ∧ verseTotal .Hebrew v1_361 = 2692 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:44 (Pym 41, 2507). -/
def v1_362 : VerseOf .Hebrew := [
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Vav, .KafFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .Vav, .Nun, .Vav],
    [.He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Resh, .Alef, .Shin],
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Zayin, .Nun, .Bet]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 41 ∧ verseTotal .Hebrew v1_362 = 2507 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:45 (Pym 83, 5286). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Qof, .Lamed, .Lamed, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Resh, .Dalet, .Pe, .Vav, .KafFinal],
    [.Vav, .He, .Shin, .Yod, .Gimel, .Vav, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 83 ∧ verseTotal .Hebrew v1_363 = 5286 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:46 (Pym 28, 1573). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Bet, .KafFinal],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .Vav, .Pe, .Tav],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 28 ∧ verseTotal .Hebrew v1_364 = 1573 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:47 (Pym 41, 3015). -/
def v1_365 : VerseOf .Hebrew := [
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Shin, .Mem, .Het, .He],
    [.Vav, .Bet, .Tet, .Vav, .Bet],
    [.Lamed, .Bet, .Bet],
    [.Mem, .Resh, .Bet],
    [.Kaf, .Lamed]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 41 ∧ verseTotal .Hebrew v1_365 = 3015 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:48 (Pym 77, 5068). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Alef, .Tav],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .KafFinal],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Tsadi, .Mem, .Alef],
    [.Vav, .Bet, .Ayin, .Yod, .Resh, .MemFinal],
    [.Vav, .Bet, .Het, .Samekh, .Resh],
    [.Kaf, .Lamed],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 77 ∧ verseTotal .Hebrew v1_366 = 5068 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:49 (Pym 55, 4214). -/
def v1_367 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Gimel, .Vav, .Yod],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Alef, .He],
    [.He, .Nun, .Shin, .Resh],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Lamed, .Shin, .Nun, .Vav]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 55 ∧ verseTotal .Hebrew v1_367 = 4214 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:50 (Pym 34, 1911). -/
def v1_368 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Yod],
    [.Ayin, .Zayin],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Lamed, .Zayin, .Qof, .NunFinal],
    [.Vav, .Nun, .Ayin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Het, .NunFinal]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 34 ∧ verseTotal .Hebrew v1_368 = 1911 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:51 (Pym 82, 7109). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Pe, .Resh, .Yod],
    [.Bet, .He, .Mem, .Tav, .KafFinal],
    [.Vav, .Pe, .Resh, .Yod],
    [.Alef, .Dalet, .Mem, .Tav, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .KafFinal],
    [.Dalet, .Gimel, .NunFinal],
    [.Tav, .Yod, .Resh, .Vav, .Shin],
    [.Vav, .Yod, .Tsadi, .He, .Resh],
    [.Shin, .Gimel, .Resh],
    [.Alef, .Lamed, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Shin, .Tav, .Resh, .Tav],
    [.Tsadi, .Alef, .Nun, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Alef, .Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 82 ∧ verseTotal .Hebrew v1_369 = 7109 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:52 (Pym 94, 7144). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Resh, .Dalet, .Tav],
    [.Het, .Mem, .Tav, .Yod, .KafFinal],
    [.He, .Gimel, .Bet, .He, .Vav, .Tav],
    [.Vav, .He, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Tet, .Het],
    [.Bet, .He, .NunFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Vav, .He, .Tsadi, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .KafFinal]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 94 ∧ verseTotal .Hebrew v1_370 = 7144 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:53 (Pym 66, 4419). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Kaf, .Lamed, .Tav],
    [.Pe, .Resh, .Yod],
    [.Bet, .Tet, .Nun, .KafFinal],
    [.Bet, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Yod, .Qof],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Bet, .KafFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 66 ∧ verseTotal .Hebrew v1_371 = 4419 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:54 (Pym 55, 4221). -/
def v1_372 : VerseOf .Hebrew := [
    [.He, .Alef, .Yod, .Shin],
    [.He, .Resh, .KafFinal],
    [.Bet, .KafFinal],
    [.Vav, .He, .Ayin, .Nun, .Gimel],
    [.Mem, .Alef, .Dalet],
    [.Tav, .Resh, .Ayin],
    [.Ayin, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Bet, .Alef, .Shin, .Tav],
    [.Het, .Yod, .Qof, .Vav],
    [.Vav, .Bet, .Yod, .Tav, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Vav, .Tav, .Yod, .Resh]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 55 ∧ verseTotal .Hebrew v1_372 = 4221 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:55 (Pym 70, 4852). -/
def v1_373 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Tav],
    [.Lamed, .Alef, .Het, .Dalet],
    [.Mem, .He, .MemFinal],
    [.Mem, .Bet, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Mem, .Bet, .Lamed, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Yod, .Qof],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Bet, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 70 ∧ verseTotal .Hebrew v1_373 = 4852 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:56 (Pym 71, 4825). -/
def v1_374 : VerseOf .Hebrew := [
    [.He, .Resh, .Kaf, .He],
    [.Bet, .KafFinal],
    [.Vav, .He, .Ayin, .Nun, .Gimel, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Samekh, .Tav, .He],
    [.Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .He],
    [.He, .Tsadi, .Gimel],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .He, .Tav, .Ayin, .Nun, .Gimel],
    [.Vav, .Mem, .Resh, .KafFinal],
    [.Tav, .Resh, .Ayin],
    [.Ayin, .Yod, .Nun, .He],
    [.Bet, .Alef, .Yod, .Shin],
    [.Het, .Yod, .Qof, .He],
    [.Vav, .Bet, .Bet, .Nun, .He],
    [.Vav, .Bet, .Bet, .Tav, .He]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 71 ∧ verseTotal .Hebrew v1_374 = 4825 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:57 (Pym 80, 6105). -/
def v1_375 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin, .Lamed, .Yod, .Tav, .He],
    [.He, .Yod, .Vav, .Tsadi, .Tav],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .He],
    [.Vav, .Bet, .Bet, .Nun, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Dalet],
    [.Kaf, .Yod],
    [.Tav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Bet, .Het, .Samekh, .Resh],
    [.Kaf, .Lamed],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Bet, .Mem, .Tsadi, .Vav, .Resh],
    [.Vav, .Bet, .Mem, .Tsadi, .Vav, .Qof],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Yod, .Qof],
    [.Lamed, .KafFinal],
    [.Alef, .Yod, .Bet, .KafFinal],
    [.Bet, .Shin, .Ayin, .Resh, .Yod, .KafFinal]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 80 ∧ verseTotal .Hebrew v1_375 = 6105 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:58 (Pym 79, 6207). -/
def v1_376 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Kaf, .Tav, .Vav, .Bet, .Yod, .MemFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Shin, .MemFinal],
    [.He, .Nun, .Kaf, .Bet, .Dalet],
    [.Vav, .He, .Nun, .Vav, .Resh, .Alef],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 79 ∧ verseTotal .Hebrew v1_376 = 6207 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:59 (Pym 58, 4272). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Lamed, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Kaf, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Kaf, .Vav, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Mem, .Kaf, .Vav, .Tav],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Nun, .Alef, .Mem, .Nun, .Vav, .Tav],
    [.Vav, .Het, .Lamed, .Yod, .MemFinal],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 58 ∧ verseTotal .Hebrew v1_377 = 4272 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:60 (Pym 40, 2710). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Bet, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Dalet, .Vav, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Resh, .Tav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Dalet, .Bet, .Qof, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 40 ∧ verseTotal .Hebrew v1_378 = 2710 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:61 (Pym 54, 3342). -/
def v1_379 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Ayin, .Lamed, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .KafFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 54 ∧ verseTotal .Hebrew v1_379 = 3342 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:62 (Pym 60, 5148). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Alef, .Resh, .Tav, .MemFinal],
    [.Bet, .Mem, .Tav, .Yod],
    [.Mem, .Ayin, .Tet],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 60 ∧ verseTotal .Hebrew v1_380 = 5148 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:63 (Pym 106, 8184). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .He, .Resh, .Bet, .Vav, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .He, .Alef, .Bet, .Yod, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Samekh, .Het, .Tav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Alef],
    [.Shin, .Mem, .He],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 106 ∧ verseTotal .Hebrew v1_381 = 8184 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:64 (Pym 77, 4803). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Yod, .Tsadi, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Tav],
    [.Shin, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Ayin, .TsadiFinal],
    [.Vav, .Alef, .Bet, .NunFinal]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 77 ∧ verseTotal .Hebrew v1_382 = 4803 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:65 (Pym 71, 3350). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Gimel, .Yod, .Ayin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Nun, .Vav, .Het],
    [.Lamed, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Bet],
    [.Resh, .Gimel, .Zayin],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Vav, .Dalet, .Alef, .Bet, .Vav, .NunFinal],
    [.Nun, .Pe, .Shin]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 71 ∧ verseTotal .Hebrew v1_383 = 3350 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:66 (Pym 46, 1966). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Het, .Yod, .Yod, .KafFinal],
    [.Tav, .Lamed, .Alef, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Vav, .Pe, .Het, .Dalet, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Alef, .Mem, .Yod, .NunFinal],
    [.Bet, .Het, .Yod, .Yod, .KafFinal]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 46 ∧ verseTotal .Hebrew v1_384 = 1966 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:67 (Pym 66, 6198). -/
def v1_385 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Qof, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Bet, .Ayin, .Resh, .Bet],
    [.Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Mem, .Pe, .Het, .Dalet],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Het, .Dalet],
    [.Vav, .Mem, .Mem, .Resh, .Alef, .He],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 66 ∧ verseTotal .Hebrew v1_385 = 6198 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:68 (Pym 85, 6675). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Yod, .Bet, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Nun, .Yod, .Vav, .Tav],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Samekh, .Yod, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Resh, .Alef, .Tav, .He],
    [.Vav, .He, .Tav, .Mem, .Kaf, .Resh, .Tav, .MemFinal],
    [.Shin, .MemFinal],
    [.Lamed, .Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Qof, .Nun, .He]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 85 ∧ verseTotal .Hebrew v1_386 = 6675 := ⟨rfl, rfl⟩

/-- Deuteronomy 28:69 (Pym 71, 6706). -/
def v1_387 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 71 ∧ verseTotal .Hebrew v1_387 = 6706 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:1 (Pym 86, 5911). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Shin, .He],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 86 ∧ verseTotal .Hebrew v1_388 = 5911 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:2 (Pym 41, 3350). -/
def v1_389 : VerseOf .Hebrew := [
    [.He, .Mem, .Samekh, .Vav, .Tav],
    [.He, .Gimel, .Dalet, .Lamed, .Tav],
    [.Alef, .Shin, .Resh],
    [.Resh, .Alef, .Vav],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.He, .Alef, .Tav, .Tav],
    [.Vav, .He, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Lamed, .Yod, .MemFinal],
    [.He, .He, .MemFinal]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 41 ∧ verseTotal .Hebrew v1_389 = 3350 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:3 (Pym 49, 2718). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Bet],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Vav, .Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 49 ∧ verseTotal .Hebrew v1_390 = 2718 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:4 (Pym 59, 3606). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .KafFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Bet, .Lamed, .Vav],
    [.Shin, .Lamed, .Mem, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Ayin, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Lamed, .Tav, .He],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .KafFinal]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 59 ∧ verseTotal .Hebrew v1_391 = 3606 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:5 (Pym 48, 3276). -/
def v1_392 : VerseOf .Hebrew := [
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed, .Tav, .MemFinal],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Vav, .Shin, .Kaf, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Tav, .Yod, .Tav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 48 ∧ verseTotal .Hebrew v1_392 = 3276 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:6 (Pym 59, 2933). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Samekh, .Yod, .Het, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Kaf, .MemFinal]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 59 ∧ verseTotal .Hebrew v1_393 = 2933 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:7 (Pym 45, 2742). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .Yod]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 45 ∧ verseTotal .Hebrew v1_394 = 2742 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:8 (Pym 52, 6634). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .Kaf, .Yod, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Vav, .NunFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 52 ∧ verseTotal .Hebrew v1_395 = 6634 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:9 (Pym 65, 3772). -/
def v1_396 : VerseOf .Hebrew := [
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Resh, .Alef, .Shin, .Yod, .Kaf, .MemFinal],
    [.Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 65 ∧ verseTotal .Hebrew v1_396 = 3772 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:10 (Pym 43, 2477). -/
def v1_397 : VerseOf .Hebrew := [
    [.Tet, .Pe, .Kaf, .MemFinal],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Gimel, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet],
    [.Mem, .Het, .Nun, .Yod, .KafFinal],
    [.Mem, .Het, .Tet, .Bet],
    [.Ayin, .Tsadi, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Shin, .Alef, .Bet],
    [.Mem, .Yod, .Mem, .Yod, .KafFinal]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 43 ∧ verseTotal .Hebrew v1_397 = 2477 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:11 (Pym 47, 2877). -/
def v1_398 : VerseOf .Hebrew := [
    [.Lamed, .Ayin, .Bet, .Resh, .KafFinal],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Vav, .Bet, .Alef, .Lamed, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Resh, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 47 ∧ verseTotal .Hebrew v1_398 = 2877 := ⟨rfl, rfl⟩

/-- Deuteronomy 29:12 (Pym 77, 4140). -/
def v1_399 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef, .Bet, .Tav, .Yod, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 77 ∧ verseTotal .Hebrew v1_399 = 4140 := ⟨rfl, rfl⟩
