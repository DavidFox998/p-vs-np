/-!
# The Tapestry — Tanakh 01-Gen, part 2 of 4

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


/-- Genesis 17:3 (Pym 31, 1601). -/
def v1_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_0_pair : verseCount .Hebrew v1_0 = 31 ∧ verseTotal .Hebrew v1_0 = 1601 := ⟨rfl, rfl⟩

/-- Genesis 17:4 (Pym 30, 1788). -/
def v1_1 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Alef, .Bet],
    [.He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v1_1_pair : verseCount .Hebrew v1_1 = 30 ∧ verseTotal .Hebrew v1_1 = 1788 := ⟨rfl, rfl⟩

/-- Genesis 17:5 (Pym 48, 3139). -/
def v1_2 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Resh, .Alef],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Mem, .KafFinal],
    [.Alef, .Bet, .Resh, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Shin, .Mem, .KafFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Bet],
    [.He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal]
  ]
theorem v1_2_pair : verseCount .Hebrew v1_2 = 48 ∧ verseTotal .Hebrew v1_2 = 3139 := ⟨rfl, rfl⟩

/-- Genesis 17:6 (Pym 40, 2542). -/
def v1_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Pe, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Mem, .Mem, .KafFinal],
    [.Yod, .Tsadi, .Alef, .Vav]
  ]
theorem v1_3_pair : verseCount .Hebrew v1_3 = 40 ∧ verseTotal .Hebrew v1_3 = 2542 := ⟨rfl, rfl⟩

/-- Genesis 17:7 (Pym 73, 4999). -/
def v1_4 : VerseOf .Hebrew := [
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal]
  ]
theorem v1_4_pair : verseCount .Hebrew v1_4 = 73 ∧ verseTotal .Hebrew v1_4 = 4999 := ⟨rfl, rfl⟩

/-- Genesis 17:8 (Pym 63, 4609). -/
def v1_5 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Resh, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Lamed, .Alef, .Het, .Zayin, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_5_pair : verseCount .Hebrew v1_5 = 63 ∧ verseTotal .Hebrew v1_5 = 4609 := ⟨rfl, rfl⟩

/-- Genesis 17:9 (Pym 50, 4619). -/
def v1_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Tav, .Shin, .Mem, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Tav, .MemFinal]
  ]
theorem v1_6_pair : verseCount .Hebrew v1_6 = 50 ∧ verseTotal .Hebrew v1_6 = 4619 := ⟨rfl, rfl⟩

/-- Genesis 17:10 (Pym 52, 3739). -/
def v1_7 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Mem, .Resh, .Vav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.He, .Mem, .Vav, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh]
  ]
theorem v1_7_pair : verseCount .Hebrew v1_7 = 52 ∧ verseTotal .Hebrew v1_7 = 3739 := ⟨rfl, rfl⟩

/-- Genesis 17:11 (Pym 40, 3514). -/
def v1_8 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Mem, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_8_pair : verseCount .Hebrew v1_8 = 40 ∧ verseTotal .Hebrew v1_8 = 3514 := ⟨rfl, rfl⟩

/-- Genesis 17:12 (Pym 66, 4620). -/
def v1_9 : VerseOf .Hebrew := [
    [.Vav, .Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Mem, .Vav, .Lamed],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Lamed, .Dalet, .Resh, .Tav, .Yod, .Kaf, .MemFinal],
    [.Yod, .Lamed, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Vav, .Mem, .Qof, .Nun, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Mem, .Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_9_pair : verseCount .Hebrew v1_9 = 66 ∧ verseTotal .Hebrew v1_9 = 4620 := ⟨rfl, rfl⟩

/-- Genesis 17:13 (Pym 50, 3829). -/
def v1_10 : VerseOf .Hebrew := [
    [.He, .Mem, .Vav, .Lamed],
    [.Yod, .Mem, .Vav, .Lamed],
    [.Yod, .Lamed, .Yod, .Dalet],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.Vav, .Mem, .Qof, .Nun, .Tav],
    [.Kaf, .Samekh, .Pe, .KafFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Bet, .Bet, .Shin, .Resh, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_10_pair : verseCount .Hebrew v1_10 = 50 ∧ verseTotal .Hebrew v1_10 = 3829 := ⟨rfl, rfl⟩

/-- Genesis 17:14 (Pym 55, 5366). -/
def v1_11 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Resh, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.He, .Nun, .Pe, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Ayin, .Mem, .Yod, .He],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.He, .Pe, .Resh]
  ]
theorem v1_11_pair : verseCount .Hebrew v1_11 = 55 ∧ verseTotal .Hebrew v1_11 = 5366 := ⟨rfl, rfl⟩

/-- Genesis 17:15 (Pym 46, 4721). -/
def v1_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Shin, .Resh, .Yod],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .Mem, .He],
    [.Shin, .Resh, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Resh, .He],
    [.Shin, .Mem, .He]
  ]
theorem v1_12_pair : verseCount .Hebrew v1_12 = 46 ∧ verseTotal .Hebrew v1_12 = 4721 := ⟨rfl, rfl⟩

/-- Genesis 17:16 (Pym 57, 3774). -/
def v1_13 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod],
    [.Mem, .Mem, .Nun, .He],
    [.Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v1_13_pair : verseCount .Hebrew v1_13 = 57 ∧ verseTotal .Hebrew v1_13 = 3774 := ⟨rfl, rfl⟩

/-- Genesis 17:17 (Pym 63, 4237). -/
def v1_14 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Lamed, .Bet, .Vav],
    [.He, .Lamed, .Bet, .NunFinal],
    [.Mem, .Alef, .He],
    [.Shin, .Nun, .He],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Resh, .He],
    [.He, .Bet, .Tav],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Tav, .Lamed, .Dalet]
  ]
theorem v1_14_pair : verseCount .Hebrew v1_14 = 63 ∧ verseTotal .Hebrew v1_14 = 4237 := ⟨rfl, rfl⟩

/-- Genesis 17:18 (Pym 35, 1337). -/
def v1_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Vav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Yod, .Het, .Yod, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v1_15_pair : verseCount .Hebrew v1_15 = 35 ∧ verseTotal .Hebrew v1_15 = 1337 := ⟨rfl, rfl⟩

/-- Genesis 17:19 (Pym 77, 7127). -/
def v1_16 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Bet, .Lamed],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Yod, .Lamed, .Dalet, .Tav],
    [.Lamed, .KafFinal],
    [.Bet, .NunFinal],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Vav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Zayin, .Resh, .Ayin, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_16_pair : verseCount .Hebrew v1_16 = 77 ∧ verseTotal .Hebrew v1_16 = 7127 := ⟨rfl, rfl⟩

/-- Genesis 17:20 (Pym 83, 7071). -/
def v1_17 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Shin, .Mem, .Ayin, .Tav, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Pe, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Vav],
    [.Bet, .Mem, .Alef, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .Alef, .MemFinal],
    [.Yod, .Vav, .Lamed, .Yod, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .Yod, .Vav],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v1_17_pair : verseCount .Hebrew v1_17 = 83 ∧ verseTotal .Hebrew v1_17 = 7071 := ⟨rfl, rfl⟩

/-- Genesis 17:21 (Pym 46, 4417). -/
def v1_18 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Qof, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Dalet],
    [.Lamed, .KafFinal],
    [.Shin, .Resh, .He],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.He, .Zayin, .He],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Alef, .Het, .Resh, .Tav]
  ]
theorem v1_18_pair : verseCount .Hebrew v1_18 = 46 ∧ verseTotal .Hebrew v1_18 = 4417 := ⟨rfl, rfl⟩

/-- Genesis 17:22 (Pym 28, 1299). -/
def v1_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_19_pair : verseCount .Hebrew v1_19 = 28 ∧ verseTotal .Hebrew v1_19 = 1299 := ⟨rfl, rfl⟩

/-- Genesis 17:23 (Pym 105, 7963). -/
def v1_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Lamed, .Yod, .Dalet, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Nun, .Tav],
    [.Kaf, .Samekh, .Pe, .Vav],
    [.Kaf, .Lamed],
    [.Zayin, .Kaf, .Resh],
    [.Bet, .Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .MemFinal],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_20_pair : verseCount .Hebrew v1_20 = 105 ∧ verseTotal .Hebrew v1_20 = 7963 := ⟨rfl, rfl⟩

/-- Genesis 17:24 (Pym 33, 3548). -/
def v1_21 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .NunFinal],
    [.Tav, .Shin, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Shin, .Nun, .He],
    [.Bet, .He, .Mem, .Lamed, .Vav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .Vav]
  ]
theorem v1_21_pair : verseCount .Hebrew v1_21 = 33 ∧ verseTotal .Hebrew v1_21 = 3548 := ⟨rfl, rfl⟩

/-- Genesis 17:25 (Pym 37, 3819). -/
def v1_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Bet, .He, .Mem, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Bet, .Shin, .Resh],
    [.Ayin, .Resh, .Lamed, .Tav, .Vav]
  ]
theorem v1_22_pair : verseCount .Hebrew v1_22 = 37 ∧ verseTotal .Hebrew v1_22 = 3819 := ⟨rfl, rfl⟩

/-- Genesis 17:26 (Pym 30, 1169). -/
def v1_23 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Nun, .Mem, .Vav, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_23_pair : verseCount .Hebrew v1_23 = 30 ∧ verseTotal .Hebrew v1_23 = 1169 := ⟨rfl, rfl⟩

/-- Genesis 17:27 (Pym 41, 3353). -/
def v1_24 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Bet, .Yod, .Tav, .Vav],
    [.Yod, .Lamed, .Yod, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Vav, .Mem, .Qof, .Nun, .Tav],
    [.Kaf, .Samekh, .PeFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .NunFinal],
    [.Nun, .Kaf, .Resh],
    [.Nun, .Mem, .Lamed, .Vav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_24_pair : verseCount .Hebrew v1_24 = 41 ∧ verseTotal .Hebrew v1_24 = 3353 := ⟨rfl, rfl⟩

/-- Genesis 18:1 (Pym 42, 1652). -/
def v1_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Lamed, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Kaf, .Het, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_25_pair : verseCount .Hebrew v1_25 = 42 ∧ verseTotal .Hebrew v1_25 = 1652 := ⟨rfl, rfl⟩

/-- Genesis 18:2 (Pym 67, 4979). -/
def v1_26 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Shin, .Lamed, .Shin, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Mem, .Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_26_pair : verseCount .Hebrew v1_26 = 67 ∧ verseTotal .Hebrew v1_26 = 4979 := ⟨rfl, rfl⟩

/-- Genesis 18:3 (Pym 41, 2165). -/
def v1_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Ayin, .Bet, .Resh],
    [.Mem, .Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .KafFinal]
  ]
theorem v1_27_pair : verseCount .Hebrew v1_27 = 41 ∧ verseTotal .Hebrew v1_27 = 2165 := ⟨rfl, rfl⟩

/-- Genesis 18:4 (Pym 34, 2401). -/
def v1_28 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Het],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Ayin, .Nun, .Vav],
    [.Tav, .Het, .Tav],
    [.He, .Ayin, .TsadiFinal]
  ]
theorem v1_28_pair : verseCount .Hebrew v1_28 = 34 ∧ verseTotal .Hebrew v1_28 = 2401 := ⟨rfl, rfl⟩

/-- Genesis 18:5 (Pym 65, 5186). -/
def v1_29 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het, .He],
    [.Pe, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Samekh, .Ayin, .Dalet, .Vav],
    [.Lamed, .Bet, .Kaf, .MemFinal],
    [.Alef, .Het, .Resh],
    [.Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .NunFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v1_29_pair : verseCount .Hebrew v1_29 = 65 ∧ verseTotal .Hebrew v1_29 = 5186 := ⟨rfl, rfl⟩

/-- Genesis 18:6 (Pym 54, 4193). -/
def v1_30 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Alef, .He, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He, .Resh, .Yod],
    [.Shin, .Lamed, .Shin],
    [.Samekh, .Alef, .Yod, .MemFinal],
    [.Qof, .Mem, .Het],
    [.Samekh, .Lamed, .Tav],
    [.Lamed, .Vav, .Shin, .Yod],
    [.Vav, .Ayin, .Shin, .Yod],
    [.Ayin, .Gimel, .Vav, .Tav]
  ]
theorem v1_30_pair : verseCount .Hebrew v1_30 = 54 ∧ verseTotal .Hebrew v1_30 = 4193 := ⟨rfl, rfl⟩

/-- Genesis 18:7 (Pym 52, 3899). -/
def v1_31 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Bet, .Qof, .Resh],
    [.Resh, .TsadiFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .NunFinal],
    [.Bet, .Qof, .Resh],
    [.Resh, .KafFinal],
    [.Vav, .Tet, .Vav, .Bet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Mem, .He, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_31_pair : verseCount .Hebrew v1_31 = 52 ∧ verseTotal .Hebrew v1_31 = 3899 := ⟨rfl, rfl⟩

/-- Genesis 18:8 (Pym 59, 3479). -/
def v1_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Het, .Mem, .Alef, .He],
    [.Vav, .Het, .Lamed, .Bet],
    [.Vav, .Bet, .NunFinal],
    [.He, .Bet, .Qof, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Tav, .Het, .Tav],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_32_pair : verseCount .Hebrew v1_32 = 59 ∧ verseTotal .Hebrew v1_32 = 3479 := ⟨rfl, rfl⟩

/-- Genesis 18:9 (Pym 32, 1907). -/
def v1_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Yod, .He],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Bet, .Alef, .He, .Lamed]
  ]
theorem v1_33_pair : verseCount .Hebrew v1_33 = 32 ∧ verseTotal .Hebrew v1_33 = 1907 := ⟨rfl, rfl⟩

/-- Genesis 18:10 (Pym 60, 4915). -/
def v1_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Vav, .Bet],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Ayin, .Tav],
    [.Het, .Yod, .He],
    [.Vav, .He, .Nun, .He],
    [.Bet, .NunFinal],
    [.Lamed, .Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Shin, .Resh, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Pe, .Tav, .Het],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_34_pair : verseCount .Hebrew v1_34 = 60 ∧ verseTotal .Hebrew v1_34 = 4915 := ⟨rfl, rfl⟩

/-- Genesis 18:11 (Pym 44, 2784). -/
def v1_35 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Shin, .Resh, .He],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Het, .Dalet, .Lamed],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Shin, .Resh, .He],
    [.Alef, .Resh, .Het],
    [.Kaf, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v1_35_pair : verseCount .Hebrew v1_35 = 44 ∧ verseTotal .Hebrew v1_35 = 2784 := ⟨rfl, rfl⟩

/-- Genesis 18:12 (Pym 43, 3167). -/
def v1_36 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Het, .Qof],
    [.Shin, .Resh, .He],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Ayin, .Dalet, .Nun, .He],
    [.Vav, .Alef, .Dalet, .Nun, .Yod],
    [.Zayin, .Qof, .NunFinal]
  ]
theorem v1_36_pair : verseCount .Hebrew v1_36 = 43 ∧ verseTotal .Hebrew v1_36 = 3167 := ⟨rfl, rfl⟩

/-- Genesis 18:13 (Pym 51, 2514). -/
def v1_37 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Tsadi, .Het, .Qof, .He],
    [.Shin, .Resh, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Alef, .PeFinal],
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Alef, .Lamed, .Dalet],
    [.Vav, .Alef, .Nun, .Yod],
    [.Zayin, .Qof, .Nun, .Tav, .Yod]
  ]
theorem v1_37_pair : verseCount .Hebrew v1_37 = 51 ∧ verseTotal .Hebrew v1_37 = 2514 := ⟨rfl, rfl⟩

/-- Genesis 18:14 (Pym 39, 2024). -/
def v1_38 : VerseOf .Hebrew := [
    [.He, .Yod, .Pe, .Lamed, .Alef],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .Ayin, .Tav],
    [.Het, .Yod, .He],
    [.Vav, .Lamed, .Shin, .Resh, .He],
    [.Bet, .NunFinal]
  ]
theorem v1_38_pair : verseCount .Hebrew v1_38 = 39 ∧ verseTotal .Hebrew v1_38 = 2024 := ⟨rfl, rfl⟩

/-- Genesis 18:15 (Pym 38, 3311). -/
def v1_39 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Het, .Shin],
    [.Shin, .Resh, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Het, .Qof, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Tsadi, .Het, .Qof, .Tav]
  ]
theorem v1_39_pair : verseCount .Hebrew v1_39 = 38 ∧ verseTotal .Hebrew v1_39 = 3311 := ⟨rfl, rfl⟩

/-- Genesis 18:16 (Pym 45, 2661). -/
def v1_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Lamed, .Shin, .Lamed, .Het, .MemFinal]
  ]
theorem v1_40_pair : verseCount .Hebrew v1_40 = 45 ∧ verseTotal .Hebrew v1_40 = 2661 := ⟨rfl, rfl⟩

/-- Genesis 18:17 (Pym 31, 1689). -/
def v1_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Mem, .Kaf, .Samekh, .He],
    [.Alef, .Nun, .Yod],
    [.Mem, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Shin, .He]
  ]
theorem v1_41_pair : verseCount .Hebrew v1_41 = 31 ∧ verseTotal .Hebrew v1_41 = 1689 := ⟨rfl, rfl⟩

/-- Genesis 18:18 (Pym 44, 1276). -/
def v1_42 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Yod, .Vav],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Ayin, .Tsadi, .Vav, .MemFinal],
    [.Vav, .Nun, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .Vav],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_42_pair : verseCount .Hebrew v1_42 = 44 ∧ verseTotal .Hebrew v1_42 = 1276 := ⟨rfl, rfl⟩

/-- Genesis 18:19 (Pym 94, 6899). -/
def v1_43 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Shin, .Mem, .Resh, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Bet, .Yod, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v1_43_pair : verseCount .Hebrew v1_43 = 94 ∧ verseTotal .Hebrew v1_43 = 6899 := ⟨rfl, rfl⟩

/-- Genesis 18:20 (Pym 41, 2092). -/
def v1_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Zayin, .Ayin, .Qof, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Kaf, .Yod],
    [.Resh, .Bet, .He],
    [.Vav, .Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Kaf, .Yod],
    [.Kaf, .Bet, .Dalet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_44_pair : verseCount .Hebrew v1_44 = 41 ∧ verseTotal .Hebrew v1_44 = 2092 := ⟨rfl, rfl⟩

/-- Genesis 18:21 (Pym 40, 1807). -/
def v1_45 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Dalet, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.He, .Kaf, .Tsadi, .Ayin, .Qof, .Tav, .He],
    [.He, .Bet, .Alef, .He],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Lamed, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Ayin, .He]
  ]
theorem v1_45_pair : verseCount .Hebrew v1_45 = 40 ∧ verseTotal .Hebrew v1_45 = 1807 := ⟨rfl, rfl⟩

/-- Genesis 18:22 (Pym 45, 1819). -/
def v1_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Samekh, .Dalet, .Mem, .He],
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_46_pair : verseCount .Hebrew v1_46 = 45 ∧ verseTotal .Hebrew v1_46 = 1819 := ⟨rfl, rfl⟩

/-- Genesis 18:23 (Pym 30, 2339). -/
def v1_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Alef, .PeFinal],
    [.Tav, .Samekh, .Pe, .He],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .MemFinal],
    [.Resh, .Shin, .Ayin]
  ]
theorem v1_47_pair : verseCount .Hebrew v1_47 = 30 ∧ verseTotal .Hebrew v1_47 = 2339 := ⟨rfl, rfl⟩

/-- Genesis 18:24 (Pym 65, 4944). -/
def v1_48 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Alef, .PeFinal],
    [.Tav, .Samekh, .Pe, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Resh, .Bet, .He]
  ]
theorem v1_48_pair : verseCount .Hebrew v1_48 = 65 ∧ verseTotal .Hebrew v1_48 = 4944 := ⟨rfl, rfl⟩

/-- Genesis 18:25 (Pym 70, 5093). -/
def v1_49 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Shin, .Tav],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Ayin, .MemFinal],
    [.Resh, .Shin, .Ayin],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Tsadi, .Dalet, .Yod, .Qof],
    [.Kaf, .Resh, .Shin, .Ayin],
    [.Het, .Lamed, .Lamed, .He],
    [.Lamed, .KafFinal],
    [.He, .Shin, .Pe, .Tet],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet]
  ]
theorem v1_49_pair : verseCount .Hebrew v1_49 = 70 ∧ verseTotal .Hebrew v1_49 = 5093 := ⟨rfl, rfl⟩

/-- Genesis 18:26 (Pym 57, 3275). -/
def v1_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Bet, .Samekh, .Dalet, .MemFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Shin, .Alef, .Tav, .Yod],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh, .MemFinal]
  ]
theorem v1_50_pair : verseCount .Hebrew v1_50 = 57 ∧ verseTotal .Hebrew v1_50 = 3275 := ⟨rfl, rfl⟩

/-- Genesis 18:27 (Pym 47, 2260). -/
def v1_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.He, .Vav, .Alef, .Lamed, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Pe, .Resh],
    [.Vav, .Alef, .Pe, .Resh]
  ]
theorem v1_51_pair : verseCount .Hebrew v1_51 = 47 ∧ verseTotal .Hebrew v1_51 = 2260 := ⟨rfl, rfl⟩

/-- Genesis 18:28 (Pym 75, 5797). -/
def v1_52 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Het, .Samekh, .Resh, .Vav, .NunFinal],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.He, .Tsadi, .Dalet, .Yod, .Qof, .MemFinal],
    [.Het, .Mem, .Shin, .He],
    [.He, .Tav, .Shin, .Het, .Yod, .Tav],
    [.Bet, .Het, .Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Het, .Yod, .Tav],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin, .He]
  ]
theorem v1_52_pair : verseCount .Hebrew v1_52 = 75 ∧ verseTotal .Hebrew v1_52 = 5797 := ⟨rfl, rfl⟩

/-- Genesis 18:29 (Pym 61, 2955). -/
def v1_53 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal]
  ]
theorem v1_53_pair : verseCount .Hebrew v1_53 = 61 ∧ verseTotal .Hebrew v1_53 = 2955 := ⟨rfl, rfl⟩

/-- Genesis 18:30 (Pym 64, 3991). -/
def v1_54 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Yod, .Het, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Tsadi, .Alef],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal]
  ]
theorem v1_54_pair : verseCount .Hebrew v1_54 = 64 ∧ verseTotal .Hebrew v1_54 = 3991 := ⟨rfl, rfl⟩

/-- Genesis 18:31 (Pym 66, 4268). -/
def v1_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.He, .Vav, .Alef, .Lamed, .Tav, .Yod],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Het, .Yod, .Tav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Ayin, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v1_55_pair : verseCount .Hebrew v1_55 = 66 ∧ verseTotal .Hebrew v1_55 = 4268 := ⟨rfl, rfl⟩

/-- Genesis 18:32 (Pym 67, 4112). -/
def v1_56 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Yod, .Het, .Resh],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .KafFinal],
    [.He, .Pe, .Ayin, .MemFinal],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav, .NunFinal],
    [.Shin, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Het, .Yod, .Tav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Ayin, .Shin, .Resh, .He]
  ]
theorem v1_56_pair : verseCount .Hebrew v1_56 = 67 ∧ verseTotal .Hebrew v1_56 = 4112 := ⟨rfl, rfl⟩

/-- Genesis 18:33 (Pym 39, 1955). -/
def v1_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Shin, .Bet],
    [.Lamed, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v1_57_pair : verseCount .Hebrew v1_57 = 39 ∧ verseTotal .Hebrew v1_57 = 1955 := ⟨rfl, rfl⟩

/-- Genesis 19:1 (Pym 68, 4299). -/
def v1_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Shin, .Nun, .Yod],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Samekh, .Dalet, .Mem, .He],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Vav, .Lamed, .Vav, .Tet],
    [.Yod, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Lamed, .Vav, .Tet],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Pe, .Yod, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He]
  ]
theorem v1_58_pair : verseCount .Hebrew v1_58 = 68 ∧ verseTotal .Hebrew v1_58 = 4299 := ⟨rfl, rfl⟩

/-- Genesis 19:2 (Pym 84, 4358). -/
def v1_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Samekh, .Vav, .Resh, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Kaf, .Mem, .Tav, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Lamed, .Dalet, .Resh, .Kaf, .Kaf, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Bet, .Resh, .Het, .Vav, .Bet],
    [.Nun, .Lamed, .Yod, .NunFinal]
  ]
theorem v1_59_pair : verseCount .Hebrew v1_59 = 84 ∧ verseTotal .Hebrew v1_59 = 4358 := ⟨rfl, rfl⟩

/-- Genesis 19:3 (Pym 55, 3183). -/
def v1_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tsadi, .Resh],
    [.Bet, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Samekh, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Pe, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav]
  ]
theorem v1_60_pair : verseCount .Hebrew v1_60 = 55 ∧ verseTotal .Hebrew v1_60 = 3183 := ⟨rfl, rfl⟩

/-- Genesis 19:4 (Pym 53, 3336). -/
def v1_61 : VerseOf .Hebrew := [
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Nun, .Shin, .Yod],
    [.Samekh, .Dalet, .MemFinal],
    [.Nun, .Samekh, .Bet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He]
  ]
theorem v1_61_pair : verseCount .Hebrew v1_61 = 53 ∧ verseTotal .Hebrew v1_61 = 3336 := ⟨rfl, rfl⟩

/-- Genesis 19:5 (Pym 62, 2596). -/
def v1_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Lamed, .Vav, .Tet],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Yod, .He],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Dalet, .Ayin, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_62_pair : verseCount .Hebrew v1_62 = 62 ∧ verseTotal .Hebrew v1_62 = 2596 := ⟨rfl, rfl⟩

/-- Genesis 19:6 (Pym 29, 1659). -/
def v1_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Lamed, .Vav, .Tet],
    [.He, .Pe, .Tav, .Het, .He],
    [.Vav, .He, .Dalet, .Lamed, .Tav],
    [.Samekh, .Gimel, .Resh],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v1_63_pair : verseCount .Hebrew v1_63 = 29 ∧ verseTotal .Hebrew v1_63 = 1659 := ⟨rfl, rfl⟩

/-- Genesis 19:7 (Pym 16, 1034). -/
def v1_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Het, .Yod],
    [.Tav, .Resh, .Ayin, .Vav]
  ]
theorem v1_64_pair : verseCount .Hebrew v1_64 = 16 ∧ verseTotal .Hebrew v1_64 = 1034 := ⟨rfl, rfl⟩

/-- Genesis 19:8 (Pym 97, 6500). -/
def v1_65 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav, .Tsadi, .Yod, .Alef, .He],
    [.Nun, .Alef],
    [.Alef, .Tav, .He, .NunFinal],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Lamed, .He, .NunFinal],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Resh, .Qof],
    [.Lamed, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.Bet, .Tsadi, .Lamed],
    [.Qof, .Resh, .Tav, .Yod]
  ]
theorem v1_65_pair : verseCount .Hebrew v1_65 = 97 ∧ verseTotal .Hebrew v1_65 = 6500 := ⟨rfl, rfl⟩

/-- Genesis 19:9 (Pym 78, 4953). -/
def v1_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Shin],
    [.He, .Lamed, .Alef, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Het, .Dalet],
    [.Bet, .Alef],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Pe, .Tet],
    [.Shin, .Pe, .Vav, .Tet],
    [.Ayin, .Tav, .He],
    [.Nun, .Resh, .Ayin],
    [.Lamed, .KafFinal],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Pe, .Tsadi, .Resh, .Vav],
    [.Bet, .Alef, .Yod, .Shin],
    [.Bet, .Lamed, .Vav, .Tet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Lamed, .Shin, .Bet, .Resh],
    [.He, .Dalet, .Lamed, .Tav]
  ]
theorem v1_66_pair : verseCount .Hebrew v1_66 = 78 ∧ verseTotal .Hebrew v1_66 = 4953 := ⟨rfl, rfl⟩

/-- Genesis 19:10 (Pym 49, 3325). -/
def v1_67 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .MemFinal],
    [.Vav, .Yod, .Bet, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Lamed, .Tav],
    [.Samekh, .Gimel, .Resh, .Vav]
  ]
theorem v1_67_pair : verseCount .Hebrew v1_67 = 49 ∧ verseTotal .Hebrew v1_67 = 3325 := ⟨rfl, rfl⟩

/-- Genesis 19:11 (Pym 53, 3647). -/
def v1_68 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Pe, .Tav, .Het],
    [.He, .Bet, .Yod, .Tav],
    [.He, .Kaf, .Vav],
    [.Bet, .Samekh, .Nun, .Vav, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Yod, .Lamed, .Alef, .Vav],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.He, .Pe, .Tav, .Het]
  ]
theorem v1_68_pair : verseCount .Hebrew v1_68 = 53 ∧ verseTotal .Hebrew v1_68 = 3647 := ⟨rfl, rfl⟩

/-- Genesis 19:12 (Pym 62, 3310). -/
def v1_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Vav, .Tet],
    [.Ayin, .Dalet],
    [.Mem, .Yod],
    [.Lamed, .KafFinal],
    [.Pe, .He],
    [.Het, .Tav, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Vav, .Tsadi, .Alef],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal]
  ]
theorem v1_69_pair : verseCount .Hebrew v1_69 = 62 ∧ verseTotal .Hebrew v1_69 = 3310 := ⟨rfl, rfl⟩

/-- Genesis 19:13 (Pym 59, 4070). -/
def v1_70 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Shin, .Het, .Tav, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Tsadi, .Ayin, .Qof, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Het, .Tav, .He]
  ]
theorem v1_70_pair : verseCount .Hebrew v1_70 = 59 ∧ verseTotal .Hebrew v1_70 = 4070 := ⟨rfl, rfl⟩

/-- Genesis 19:14 (Pym 86, 4704). -/
def v1_71 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Vav, .Tet],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Het, .Tav, .Nun, .Yod, .Vav],
    [.Lamed, .Qof, .Het, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .Mem, .Vav],
    [.Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Mem, .Shin, .Het, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Mem, .Tsadi, .Het, .Qof],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Het, .Tav, .Nun, .Yod, .Vav]
  ]
theorem v1_71_pair : verseCount .Hebrew v1_71 = 86 ∧ verseTotal .Hebrew v1_71 = 4704 := ⟨rfl, rfl⟩

/-- Genesis 19:15 (Pym 74, 5926). -/
def v1_72 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Mem, .Vav],
    [.He, .Shin, .Het, .Resh],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Yod, .Tsadi, .Vav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Bet, .Lamed, .Vav, .Tet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Vav, .MemFinal],
    [.Qof, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.He, .Nun, .Mem, .Tsadi, .Alef, .Tav],
    [.Pe, .NunFinal],
    [.Tav, .Samekh, .Pe, .He],
    [.Bet, .Ayin, .Vav, .NunFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v1_72_pair : verseCount .Hebrew v1_72 = 74 ∧ verseTotal .Hebrew v1_72 = 5926 := ⟨rfl, rfl⟩

/-- Genesis 19:16 (Pym 76, 4279). -/
def v1_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Mem, .He, .Mem, .He],
    [.Vav, .Yod, .Het, .Zayin, .Qof, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Bet, .Het, .Mem, .Lamed, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .He, .Vav],
    [.Vav, .Yod, .Nun, .Het, .He, .Vav],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh]
  ]
theorem v1_73_pair : verseCount .Hebrew v1_73 = 76 ∧ verseTotal .Hebrew v1_73 = 4279 := ⟨rfl, rfl⟩

/-- Genesis 19:17 (Pym 73, 4162). -/
def v1_74 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .Tet],
    [.Ayin, .Lamed],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Yod, .Tet],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Kaf, .Lamed],
    [.He, .Kaf, .Kaf, .Resh],
    [.He, .He, .Resh, .He],
    [.He, .Mem, .Lamed, .Tet],
    [.Pe, .NunFinal],
    [.Tav, .Samekh, .Pe, .He]
  ]
theorem v1_74_pair : verseCount .Hebrew v1_74 = 73 ∧ verseTotal .Hebrew v1_74 = 4162 := ⟨rfl, rfl⟩

/-- Genesis 19:18 (Pym 20, 525). -/
def v1_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav, .Tet],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_75_pair : verseCount .Hebrew v1_75 = 20 ∧ verseTotal .Hebrew v1_75 = 525 := ⟨rfl, rfl⟩

/-- Genesis 19:19 (Pym 88, 5734). -/
def v1_76 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Alef],
    [.Ayin, .Bet, .Dalet, .KafFinal],
    [.Het, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Vav, .Tav, .Gimel, .Dalet, .Lamed],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Lamed, .He, .Het, .Yod, .Vav, .Tav],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .He, .Mem, .Lamed, .Tet],
    [.He, .He, .Resh, .He],
    [.Pe, .NunFinal],
    [.Tav, .Dalet, .Bet, .Qof, .Nun, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Mem, .Tav, .Yod]
  ]
theorem v1_76_pair : verseCount .Hebrew v1_76 = 88 ∧ verseTotal .Hebrew v1_76 = 5734 := ⟨rfl, rfl⟩

/-- Genesis 19:20 (Pym 60, 3822). -/
def v1_77 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Qof, .Resh, .Bet, .He],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.Shin, .Mem, .He],
    [.Vav, .He, .Yod, .Alef],
    [.Mem, .Tsadi, .Ayin, .Resh],
    [.Alef, .Mem, .Lamed, .Tet, .He],
    [.Nun, .Alef],
    [.Shin, .Mem, .He],
    [.He, .Lamed, .Alef],
    [.Mem, .Tsadi, .Ayin, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v1_77_pair : verseCount .Hebrew v1_77 = 60 ∧ verseTotal .Hebrew v1_77 = 3822 := ⟨rfl, rfl⟩

/-- Genesis 19:21 (Pym 52, 3961). -/
def v1_78 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Nun, .Shin, .Alef, .Tav, .Yod],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Pe, .Kaf, .Yod],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav]
  ]
theorem v1_78_pair : verseCount .Hebrew v1_78 = 52 ∧ verseTotal .Hebrew v1_78 = 3961 := ⟨rfl, rfl⟩

/-- Genesis 19:22 (Pym 51, 3708). -/
def v1_79 : VerseOf .Hebrew := [
    [.Mem, .He, .Resh],
    [.He, .Mem, .Lamed, .Tet],
    [.Shin, .Mem, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Bet, .Alef, .KafFinal],
    [.Shin, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Tsadi, .Vav, .Ayin, .Resh]
  ]
theorem v1_79_pair : verseCount .Hebrew v1_79 = 51 ∧ verseTotal .Hebrew v1_79 = 3708 := ⟨rfl, rfl⟩

/-- Genesis 19:23 (Pym 23, 1561). -/
def v1_80 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Shin],
    [.Yod, .Tsadi, .Alef],
    [.Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Vav, .Tet],
    [.Bet, .Alef],
    [.Tsadi, .Ayin, .Resh, .He]
  ]
theorem v1_80_pair : verseCount .Hebrew v1_80 = 23 ∧ verseTotal .Hebrew v1_80 = 1561 := ⟨rfl, rfl⟩

/-- Genesis 19:24 (Pym 44, 2873). -/
def v1_81 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Mem, .Tet, .Yod, .Resh],
    [.Ayin, .Lamed],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Mem, .Resh, .He],
    [.Gimel, .Pe, .Resh, .Yod, .Tav],
    [.Vav, .Alef, .Shin],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_81_pair : verseCount .Hebrew v1_81 = 44 ∧ verseTotal .Hebrew v1_81 = 2873 := ⟨rfl, rfl⟩

/-- Genesis 19:25 (Pym 47, 2888). -/
def v1_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Kaf, .Kaf, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Mem, .Het],
    [.He, .Alef, .Dalet, .Mem, .He]
  ]
theorem v1_82_pair : verseCount .Hebrew v1_82 = 47 ∧ verseTotal .Hebrew v1_82 = 2888 := ⟨rfl, rfl⟩

/-- Genesis 19:26 (Pym 25, 2040). -/
def v1_83 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Tet],
    [.Alef, .Shin, .Tav, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Vav, .Tav, .He, .Yod],
    [.Nun, .Tsadi, .Yod, .Bet],
    [.Mem, .Lamed, .Het]
  ]
theorem v1_83_pair : verseCount .Hebrew v1_83 = 25 ∧ verseTotal .Hebrew v1_83 = 2040 := ⟨rfl, rfl⟩

/-- Genesis 19:27 (Pym 38, 2672). -/
def v1_84 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Dalet],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_84_pair : verseCount .Hebrew v1_84 = 38 ∧ verseTotal .Hebrew v1_84 = 2672 := ⟨rfl, rfl⟩

/-- Genesis 19:28 (Pym 62, 3712). -/
def v1_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Qof, .PeFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Kaf, .Resh],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Qof, .Yod, .Tet, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Qof, .Yod, .Tet, .Resh],
    [.He, .Kaf, .Bet, .Shin, .NunFinal]
  ]
theorem v1_85_pair : verseCount .Hebrew v1_85 = 62 ∧ verseTotal .Hebrew v1_85 = 3712 := ⟨rfl, rfl⟩

/-- Genesis 19:29 (Pym 81, 5860). -/
def v1_86 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Het, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Kaf, .Kaf, .Resh],
    [.Vav, .Yod, .Zayin, .Kaf, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .He, .Pe, .Kaf, .He],
    [.Bet, .He, .Pe, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Bet],
    [.Bet, .He, .NunFinal],
    [.Lamed, .Vav, .Tet]
  ]
theorem v1_86_pair : verseCount .Hebrew v1_86 = 81 ∧ verseTotal .Hebrew v1_86 = 5860 := ⟨rfl, rfl⟩

/-- Genesis 19:30 (Pym 66, 5564). -/
def v1_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Lamed, .Vav, .Tet],
    [.Mem, .Tsadi, .Vav, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .He, .Resh],
    [.Vav, .Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Ayin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Tsadi, .Vav, .Ayin, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Shin, .Tav, .Yod],
    [.Bet, .Nun, .Tav, .Yod, .Vav]
  ]
theorem v1_87_pair : verseCount .Hebrew v1_87 = 66 ∧ verseTotal .Hebrew v1_87 = 5564 := ⟨rfl, rfl⟩

/-- Genesis 19:31 (Pym 57, 2992). -/
def v1_88 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Dalet, .Resh, .KafFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_88_pair : verseCount .Hebrew v1_88 = 57 ∧ verseTotal .Hebrew v1_88 = 2992 := ⟨rfl, rfl⟩

/-- Genesis 19:32 (Pym 40, 2014). -/
def v1_89 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .He],
    [.Nun, .Shin, .Qof, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Nun, .Shin, .Kaf, .Bet, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Mem, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Zayin, .Resh, .Ayin]
  ]
theorem v1_89_pair : verseCount .Hebrew v1_89 = 40 ∧ verseTotal .Hebrew v1_89 = 2014 := ⟨rfl, rfl⟩

/-- Genesis 19:33 (Pym 62, 3901). -/
def v1_90 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Qof, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He, .NunFinal],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Bet, .Alef],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Vav, .Tav, .Shin, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Shin, .Kaf, .Bet, .He],
    [.Vav, .Bet, .Qof, .Vav, .Mem, .He]
  ]
theorem v1_90_pair : verseCount .Hebrew v1_90 = 62 ∧ verseTotal .Hebrew v1_90 = 3901 := ⟨rfl, rfl⟩

/-- Genesis 19:34 (Pym 83, 5192). -/
def v1_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.He, .NunFinal],
    [.Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Alef, .Mem, .Shin],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.Nun, .Shin, .Qof, .Nun, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Gimel, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Bet, .Alef, .Yod],
    [.Shin, .Kaf, .Bet, .Yod],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Nun, .Het, .Yod, .He],
    [.Mem, .Alef, .Bet, .Yod, .Nun, .Vav],
    [.Zayin, .Resh, .Ayin]
  ]
theorem v1_91_pair : verseCount .Hebrew v1_91 = 83 ∧ verseTotal .Hebrew v1_91 = 5192 := ⟨rfl, rfl⟩

/-- Genesis 19:35 (Pym 61, 3915). -/
def v1_92 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Qof, .Yod, .NunFinal],
    [.Gimel, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .He, .NunFinal],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Tav, .Qof, .MemFinal],
    [.He, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Tav, .Shin, .Kaf, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Shin, .Kaf, .Bet, .He],
    [.Vav, .Bet, .Qof, .Mem, .He]
  ]
theorem v1_92_pair : verseCount .Hebrew v1_92 = 61 ∧ verseTotal .Hebrew v1_92 = 3915 := ⟨rfl, rfl⟩

/-- Genesis 19:36 (Pym 22, 1992). -/
def v1_93 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Vav, .Tet],
    [.Mem, .Alef, .Bet, .Yod, .He, .NunFinal]
  ]
theorem v1_93_pair : verseCount .Hebrew v1_93 = 22 ∧ verseTotal .Hebrew v1_93 = 1992 := ⟨rfl, rfl⟩

/-- Genesis 19:37 (Pym 40, 2045). -/
def v1_94 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.He, .Bet, .Kaf, .Yod, .Resh, .He],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_94_pair : verseCount .Hebrew v1_94 = 40 ∧ verseTotal .Hebrew v1_94 = 2045 := ⟨rfl, rfl⟩

/-- Genesis 19:38 (Pym 50, 2155). -/
def v1_95 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Ayin, .Yod, .Resh, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Yod, .Lamed, .Dalet, .He],
    [.Bet, .NunFinal],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .Bet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_95_pair : verseCount .Hebrew v1_95 = 50 ∧ verseTotal .Hebrew v1_95 = 2155 := ⟨rfl, rfl⟩

/-- Genesis 20:1 (Pym 45, 3112). -/
def v1_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Qof, .Dalet, .Shin],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.Shin, .Vav, .Resh],
    [.Vav, .Yod, .Gimel, .Resh],
    [.Bet, .Gimel, .Resh, .Resh]
  ]
theorem v1_96_pair : verseCount .Hebrew v1_96 = 45 ∧ verseTotal .Hebrew v1_96 = 3112 := ⟨rfl, rfl⟩

/-- Genesis 20:2 (Pym 52, 4159). -/
def v1_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Het, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Resh, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Resh, .He]
  ]
theorem v1_97_pair : verseCount .Hebrew v1_97 = 52 ∧ verseTotal .Hebrew v1_97 = 4159 := ⟨rfl, rfl⟩

/-- Genesis 20:3 (Pym 63, 3285). -/
def v1_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Lamed, .Vav, .MemFinal],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Nun, .KafFinal],
    [.Mem, .Tav],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Ayin, .Lamed, .Tav],
    [.Bet, .Ayin, .Lamed]
  ]
theorem v1_98_pair : verseCount .Hebrew v1_98 = 63 ∧ verseTotal .Hebrew v1_98 = 3285 := ⟨rfl, rfl⟩

/-- Genesis 20:4 (Pym 39, 1689). -/
def v1_99 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Bet],
    [.Alef, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Gimel, .Vav, .Yod],
    [.Gimel, .MemFinal],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Tav, .He, .Resh, .Gimel]
  ]
theorem v1_99_pair : verseCount .Hebrew v1_99 = 39 ∧ verseTotal .Hebrew v1_99 = 1689 := ⟨rfl, rfl⟩

/-- Genesis 20:5 (Pym 61, 3126). -/
def v1_100 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .Vav, .Alef],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Yod],
    [.Alef, .Het, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Yod, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Het, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod],
    [.Vav, .Bet, .Nun, .Qof, .Yod, .NunFinal],
    [.Kaf, .Pe, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Zayin, .Alef, .Tav]
  ]
theorem v1_100_pair : verseCount .Hebrew v1_100 = 61 ∧ verseTotal .Hebrew v1_100 = 3126 := ⟨rfl, rfl⟩

/-- Genesis 20:6 (Pym 86, 5076). -/
def v1_101 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Het, .Lamed, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Tav, .MemFinal],
    [.Lamed, .Bet, .Bet, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Het, .Shin, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Vav, .Tav, .KafFinal],
    [.Mem, .Het, .Tet, .Vav],
    [.Lamed, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Lamed, .Nun, .Gimel, .Ayin],
    [.Alef, .Lamed, .Yod, .He]
  ]
theorem v1_101_pair : verseCount .Hebrew v1_101 = 86 ∧ verseTotal .Hebrew v1_101 = 5076 := ⟨rfl, rfl⟩

/-- Genesis 20:7 (Pym 70, 5480). -/
def v1_102 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Bet],
    [.Alef, .Shin, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Nun, .Bet, .Yod, .Alef],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .KafFinal],
    [.Vav, .Het, .Yod, .He],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .Nun, .KafFinal],
    [.Mem, .Shin, .Yod, .Bet],
    [.Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Mem, .Vav, .Tav],
    [.Tav, .Mem, .Vav, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .KafFinal]
  ]
theorem v1_102_pair : verseCount .Hebrew v1_102 = 70 ∧ verseTotal .Hebrew v1_102 = 5480 := ⟨rfl, rfl⟩

/-- Genesis 20:8 (Pym 69, 3046). -/
def v1_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_103_pair : verseCount .Hebrew v1_103 = 69 ∧ verseTotal .Hebrew v1_103 = 3046 := ⟨rfl, rfl⟩

/-- Genesis 20:9 (Pym 91, 5972). -/
def v1_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Bet, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Tav, .Yod],
    [.Het, .Tet, .Alef, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Mem, .Ayin, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .Vav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v1_104_pair : verseCount .Hebrew v1_104 = 91 ∧ verseTotal .Hebrew v1_104 = 5972 := ⟨rfl, rfl⟩

/-- Genesis 20:10 (Pym 39, 2734). -/
def v1_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .He],
    [.Resh, .Alef, .Yod, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_105_pair : verseCount .Hebrew v1_105 = 39 ∧ verseTotal .Hebrew v1_105 = 2734 := ⟨rfl, rfl⟩

/-- Genesis 20:11 (Pym 55, 3746). -/
def v1_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Resh, .Qof],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Resh, .Alef, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Resh, .Gimel, .Vav, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Tav, .Yod]
  ]
theorem v1_106_pair : verseCount .Hebrew v1_106 = 55 ∧ verseTotal .Hebrew v1_106 = 3746 := ⟨rfl, rfl⟩

/-- Genesis 20:12 (Pym 38, 2293). -/
def v1_107 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Mem, .Nun, .He],
    [.Alef, .Het, .Tav, .Yod],
    [.Bet, .Tav],
    [.Alef, .Bet, .Yod],
    [.He, .Vav, .Alef],
    [.Alef, .KafFinal],
    [.Lamed, .Alef],
    [.Bet, .Tav],
    [.Alef, .Mem, .Yod],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_107_pair : verseCount .Hebrew v1_107 = 38 ∧ verseTotal .Hebrew v1_107 = 2293 := ⟨rfl, rfl⟩

/-- Genesis 20:13 (Pym 81, 5285). -/
def v1_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Vav],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Zayin, .He],
    [.Het, .Samekh, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Ayin, .Shin, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Vav, .Alef],
    [.Shin, .Mem, .He],
    [.Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Yod],
    [.Alef, .Het, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v1_108_pair : verseCount .Hebrew v1_108 = 81 ∧ verseTotal .Hebrew v1_108 = 5285 := ⟨rfl, rfl⟩

/-- Genesis 20:14 (Pym 53, 4313). -/
def v1_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Het, .Tav],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_109_pair : verseCount .Hebrew v1_109 = 53 ∧ verseTotal .Hebrew v1_109 = 4313 := ⟨rfl, rfl⟩

/-- Genesis 20:15 (Pym 35, 1394). -/
def v1_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Bet]
  ]
theorem v1_110_pair : verseCount .Hebrew v1_110 = 35 ∧ verseTotal .Hebrew v1_110 = 1394 := ⟨rfl, rfl⟩

/-- Genesis 20:16 (Pym 62, 4773). -/
def v1_111 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Resh, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Kaf, .Samekh, .Vav, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Vav, .Nun, .Kaf, .Het, .Tav]
  ]
theorem v1_111_pair : verseCount .Hebrew v1_111 = 62 ∧ verseTotal .Hebrew v1_111 = 4773 := ⟨rfl, rfl⟩

/-- Genesis 20:17 (Pym 56, 3451). -/
def v1_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Pe, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Mem, .He, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Dalet, .Vav]
  ]
theorem v1_112_pair : verseCount .Hebrew v1_112 = 56 ∧ verseTotal .Hebrew v1_112 = 3451 := ⟨rfl, rfl⟩

/-- Genesis 20:18 (Pym 46, 3455). -/
def v1_113 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Resh],
    [.Ayin, .Tsadi, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Resh, .Het, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_113_pair : verseCount .Hebrew v1_113 = 46 ∧ verseTotal .Hebrew v1_113 = 3455 := ⟨rfl, rfl⟩

/-- Genesis 21:1 (Pym 39, 3558). -/
def v1_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Resh, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Resh, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_114_pair : verseCount .Hebrew v1_114 = 39 ∧ verseTotal .Hebrew v1_114 = 3558 := ⟨rfl, rfl⟩

/-- Genesis 21:2 (Pym 44, 3439). -/
def v1_115 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Resh],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Shin, .Resh, .He],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .NunFinal],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod, .Vav],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_115_pair : verseCount .Hebrew v1_115 = 44 ∧ verseTotal .Hebrew v1_115 = 3439 := ⟨rfl, rfl⟩

/-- Genesis 21:3 (Pym 40, 2794). -/
def v1_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.Bet, .Nun, .Vav],
    [.He, .Nun, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Shin, .Resh, .He],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_116_pair : verseCount .Hebrew v1_116 = 40 ∧ verseTotal .Hebrew v1_116 = 2794 := ⟨rfl, rfl⟩

/-- Genesis 21:4 (Pym 43, 3058). -/
def v1_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Nun, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_117_pair : verseCount .Hebrew v1_117 = 43 ∧ verseTotal .Hebrew v1_117 = 3058 := ⟨rfl, rfl⟩

/-- Genesis 21:5 (Pym 30, 1852). -/
def v1_118 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Bet, .He, .Vav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_118_pair : verseCount .Hebrew v1_118 = 30 ∧ verseTotal .Hebrew v1_118 = 1852 := ⟨rfl, rfl⟩

/-- Genesis 21:6 (Pym 33, 2564). -/
def v1_119 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Resh, .He],
    [.Tsadi, .Het, .Qof],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Shin, .Mem, .Ayin],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Yod]
  ]
theorem v1_119_pair : verseCount .Hebrew v1_119 = 33 ∧ verseTotal .Hebrew v1_119 = 2564 := ⟨rfl, rfl⟩

/-- Genesis 21:7 (Pym 44, 2601). -/
def v1_120 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Mem, .Lamed, .Lamed],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Yod, .Nun, .Yod, .Qof, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Resh, .He],
    [.Kaf, .Yod],
    [.Yod, .Lamed, .Dalet, .Tav, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Zayin, .Qof, .Nun, .Yod, .Vav]
  ]
theorem v1_120_pair : verseCount .Hebrew v1_120 = 44 ∧ verseTotal .Hebrew v1_120 = 2601 := ⟨rfl, rfl⟩

/-- Genesis 21:8 (Pym 45, 2358). -/
def v1_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Gimel, .Mem, .Lamed],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Gimel, .Mem, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_121_pair : verseCount .Hebrew v1_121 = 45 ∧ verseTotal .Hebrew v1_121 = 2358 := ⟨rfl, rfl⟩

/-- Genesis 21:9 (Pym 37, 3584). -/
def v1_122 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .Alef],
    [.Shin, .Resh, .He],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Gimel, .Resh],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Tsadi, .Het, .Qof]
  ]
theorem v1_122_pair : verseCount .Hebrew v1_122 = 37 ∧ verseTotal .Hebrew v1_122 = 3584 := ⟨rfl, rfl⟩

/-- Genesis 21:10 (Pym 57, 3943). -/
def v1_123 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Gimel, .Resh, .Shin],
    [.He, .Alef, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Yod, .Resh, .Shin],
    [.Bet, .NunFinal],
    [.He, .Alef, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_123_pair : verseCount .Hebrew v1_123 = 57 ∧ verseTotal .Hebrew v1_123 = 3943 := ⟨rfl, rfl⟩

/-- Genesis 21:11 (Pym 30, 1501). -/
def v1_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.He, .Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Vav, .Dalet, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_124_pair : verseCount .Hebrew v1_124 = 30 ∧ verseTotal .Hebrew v1_124 = 1501 := ⟨rfl, rfl⟩

/-- Genesis 21:12 (Pym 80, 5270). -/
def v1_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Mem, .Tav, .KafFinal],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Shin, .Resh, .He],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .He],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tsadi, .Het, .Qof],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .KafFinal],
    [.Zayin, .Resh, .Ayin]
  ]
theorem v1_125_pair : verseCount .Hebrew v1_125 = 80 ∧ verseTotal .Hebrew v1_125 = 5270 := ⟨rfl, rfl⟩

/-- Genesis 21:13 (Pym 30, 1348). -/
def v1_126 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .NunFinal],
    [.He, .Alef, .Mem, .He],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Alef, .Shin, .Yod, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Vav, .Alef]
  ]
theorem v1_126_pair : verseCount .Hebrew v1_126 = 30 ∧ verseTotal .Hebrew v1_126 = 1348 := ⟨rfl, rfl⟩

/-- Genesis 21:14 (Pym 77, 6154). -/
def v1_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Het, .Mem, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Resh],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Tav, .Ayin],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_127_pair : verseCount .Hebrew v1_127 = 77 ∧ verseTotal .Hebrew v1_127 = 6154 := ⟨rfl, rfl⟩

/-- Genesis 21:15 (Pym 37, 3100). -/
def v1_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Mem, .Tav],
    [.Vav, .Tav, .Shin, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Tav, .Het, .Tav],
    [.Alef, .Het, .Dalet],
    [.He, .Shin, .Yod, .Het, .MemFinal]
  ]
theorem v1_128_pair : verseCount .Hebrew v1_128 = 37 ∧ verseTotal .Hebrew v1_128 = 3100 := ⟨rfl, rfl⟩

/-- Genesis 21:16 (Pym 68, 5989). -/
def v1_129 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Shin, .Bet],
    [.Lamed, .He],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.He, .Resh, .Het, .Qof],
    [.Kaf, .Mem, .Tet, .Het, .Vav, .Yod],
    [.Qof, .Shin, .Tav],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Alef, .He],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Yod, .Lamed, .Dalet],
    [.Vav, .Tav, .Shin, .Bet],
    [.Mem, .Nun, .Gimel, .Dalet],
    [.Vav, .Tav, .Shin, .Alef],
    [.Alef, .Tav],
    [.Qof, .Lamed, .He],
    [.Vav, .Tav, .Bet, .KafFinal]
  ]
theorem v1_129_pair : verseCount .Hebrew v1_129 = 68 ∧ verseTotal .Hebrew v1_129 = 5989 := ⟨rfl, rfl⟩

/-- Genesis 21:17 (Pym 94, 5712). -/
def v1_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Gimel, .Resh],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Mem, .He],
    [.Lamed, .KafFinal],
    [.He, .Gimel, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Yod],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Bet, .Alef, .Shin, .Resh],
    [.He, .Vav, .Alef],
    [.Shin, .MemFinal]
  ]
theorem v1_130_pair : verseCount .Hebrew v1_130 = 94 ∧ verseTotal .Hebrew v1_130 = 5712 := ⟨rfl, rfl⟩

/-- Genesis 21:18 (Pym 43, 2311). -/
def v1_131 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Mem, .Yod],
    [.Shin, .Alef, .Yod],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .He, .Het, .Zayin, .Yod, .Qof, .Yod],
    [.Alef, .Tav],
    [.Yod, .Dalet, .KafFinal],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Gimel, .Vav, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Shin, .Yod, .Mem, .Nun, .Vav]
  ]
theorem v1_131_pair : verseCount .Hebrew v1_131 = 43 ∧ verseTotal .Hebrew v1_131 = 2311 := ⟨rfl, rfl⟩

/-- Genesis 21:19 (Pym 55, 5145). -/
def v1_132 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Qof, .Het],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He],
    [.Vav, .Tav, .Resh, .Alef],
    [.Bet, .Alef, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Het, .Mem, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Qof],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh]
  ]
theorem v1_132_pair : verseCount .Hebrew v1_132 = 55 ∧ verseTotal .Hebrew v1_132 = 5145 := ⟨rfl, rfl⟩

/-- Genesis 21:20 (Pym 39, 2500). -/
def v1_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Bet, .He],
    [.Qof, .Shin, .Tav]
  ]
theorem v1_133_pair : verseCount .Hebrew v1_133 = 39 ∧ verseTotal .Hebrew v1_133 = 2500 := ⟨rfl, rfl⟩

/-- Genesis 21:21 (Pym 34, 2511). -/
def v1_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Pe, .Alef, .Resh, .NunFinal],
    [.Vav, .Tav, .Qof, .Het],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Vav],
    [.Alef, .Shin, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v1_134_pair : verseCount .Hebrew v1_134 = 34 ∧ verseTotal .Hebrew v1_134 = 2511 := ⟨rfl, rfl⟩

/-- Genesis 21:22 (Pym 64, 3725). -/
def v1_135 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Pe, .Yod, .Kaf, .Lamed],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .He]
  ]
theorem v1_135_pair : verseCount .Hebrew v1_135 = 64 ∧ verseTotal .Hebrew v1_135 = 3725 := ⟨rfl, rfl⟩

/-- Genesis 21:23 (Pym 79, 6348). -/
def v1_136 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Yod],
    [.Bet, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.He, .Nun, .He],
    [.Alef, .MemFinal],
    [.Tav, .Shin, .Qof, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Lamed, .Nun, .Yod, .Nun, .Yod],
    [.Vav, .Lamed, .Nun, .Kaf, .Dalet, .Yod],
    [.Kaf, .Het, .Samekh, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Resh, .Tav, .He],
    [.Bet, .He]
  ]
theorem v1_136_pair : verseCount .Hebrew v1_136 = 79 ∧ verseTotal .Hebrew v1_136 = 6348 := ⟨rfl, rfl⟩

/-- Genesis 21:24 (Pym 18, 959). -/
def v1_137 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Shin, .Bet, .Ayin]
  ]
theorem v1_137_pair : verseCount .Hebrew v1_137 = 18 ∧ verseTotal .Hebrew v1_137 = 959 := ⟨rfl, rfl⟩

/-- Genesis 21:25 (Pym 48, 2342). -/
def v1_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Kaf, .Het],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.Bet, .Alef, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Gimel, .Zayin, .Lamed, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal]
  ]
theorem v1_138_pair : verseCount .Hebrew v1_138 = 48 ∧ verseTotal .Hebrew v1_138 = 2342 := ⟨rfl, rfl⟩

/-- Genesis 21:26 (Pym 68, 4361). -/
def v1_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.He, .Gimel, .Dalet, .Tav],
    [.Lamed, .Yod],
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v1_139_pair : verseCount .Hebrew v1_139 = 68 ∧ verseTotal .Hebrew v1_139 = 4361 := ⟨rfl, rfl⟩

/-- Genesis 21:27 (Pym 42, 3079). -/
def v1_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v1_140_pair : verseCount .Hebrew v1_140 = 42 ∧ verseTotal .Hebrew v1_140 = 3079 := ⟨rfl, rfl⟩

/-- Genesis 21:28 (Pym 27, 2088). -/
def v1_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Bet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Bet, .Shin, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Lamed, .Bet, .Dalet, .He, .NunFinal]
  ]
theorem v1_141_pair : verseCount .Hebrew v1_141 = 27 ∧ verseTotal .Hebrew v1_141 = 2088 := ⟨rfl, rfl⟩

/-- Genesis 21:29 (Pym 46, 2968). -/
def v1_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .He],
    [.He, .Nun, .He],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Bet, .Shin, .Tav],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tsadi, .Bet, .Tav],
    [.Lamed, .Bet, .Dalet, .Nun, .He]
  ]
theorem v1_142_pair : verseCount .Hebrew v1_142 = 46 ∧ verseTotal .Hebrew v1_142 = 2968 := ⟨rfl, rfl⟩

/-- Genesis 21:30 (Pym 55, 4953). -/
def v1_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Bet, .Shin, .Tav],
    [.Tav, .Qof, .Het],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .Dalet, .He],
    [.Kaf, .Yod],
    [.Het, .Pe, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Bet, .Alef, .Resh],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v1_143_pair : verseCount .Hebrew v1_143 = 55 ∧ verseTotal .Hebrew v1_143 = 4953 := ⟨rfl, rfl⟩

/-- Genesis 21:31 (Pym 36, 2482). -/
def v1_144 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Kaf, .Yod],
    [.Shin, .MemFinal],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v1_144_pair : verseCount .Hebrew v1_144 = 36 ∧ verseTotal .Hebrew v1_144 = 2482 := ⟨rfl, rfl⟩

/-- Genesis 21:32 (Pym 54, 4341). -/
def v1_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Resh, .Tav, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Vav, .Pe, .Yod, .Kaf, .Lamed],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_145_pair : verseCount .Hebrew v1_145 = 54 ∧ verseTotal .Hebrew v1_145 = 4341 := ⟨rfl, rfl⟩

/-- Genesis 21:33 (Pym 34, 2205). -/
def v1_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tet, .Ayin],
    [.Alef, .Shin, .Lamed],
    [.Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v1_146_pair : verseCount .Hebrew v1_146 = 34 ∧ verseTotal .Hebrew v1_146 = 2205 := ⟨rfl, rfl⟩

/-- Genesis 21:34 (Pym 27, 1972). -/
def v1_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v1_147_pair : verseCount .Hebrew v1_147 = 27 ∧ verseTotal .Hebrew v1_147 = 1972 := ⟨rfl, rfl⟩

/-- Genesis 22:1 (Pym 57, 2327). -/
def v1_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Samekh, .He],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v1_148_pair : verseCount .Hebrew v1_148 = 57 ∧ verseTotal .Hebrew v1_148 = 2327 := ⟨rfl, rfl⟩

/-- Genesis 22:2 (Pym 81, 5321). -/
def v1_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Qof, .Het],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Het, .Yod, .Dalet, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .KafFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Resh, .Yod, .He],
    [.Vav, .He, .Ayin, .Lamed, .He, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Alef, .Het, .Dalet],
    [.He, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_149_pair : verseCount .Hebrew v1_149 = 81 ∧ verseTotal .Hebrew v1_149 = 5321 := ⟨rfl, rfl⟩

/-- Genesis 22:3 (Pym 92, 5986). -/
def v1_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Alef, .Tav],
    [.Het, .Mem, .Resh, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Bet, .Qof, .Ayin],
    [.Ayin, .Tsadi, .Yod],
    [.Ayin, .Lamed, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_150_pair : verseCount .Hebrew v1_150 = 92 ∧ verseTotal .Hebrew v1_150 = 5986 := ⟨rfl, rfl⟩

/-- Genesis 22:4 (Pym 41, 2982). -/
def v1_151 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Mem, .Resh, .Het, .Qof]
  ]
theorem v1_151_pair : verseCount .Hebrew v1_151 = 41 ∧ verseTotal .Hebrew v1_151 = 2982 := ⟨rfl, rfl⟩

/-- Genesis 22:5 (Pym 67, 3571). -/
def v1_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Shin, .Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Pe, .He],
    [.Ayin, .MemFinal],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Nun, .Lamed, .Kaf, .He],
    [.Ayin, .Dalet],
    [.Kaf, .He],
    [.Vav, .Nun, .Shin, .Tav, .Het, .Vav, .He],
    [.Vav, .Nun, .Shin, .Vav, .Bet, .He],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v1_152_pair : verseCount .Hebrew v1_152 = 67 ∧ verseTotal .Hebrew v1_152 = 3571 := ⟨rfl, rfl⟩

/-- Genesis 22:6 (Pym 67, 4036). -/
def v1_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Tsadi, .Yod],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Alef, .Kaf, .Lamed, .Tav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_153_pair : verseCount .Hebrew v1_153 = 67 ∧ verseTotal .Hebrew v1_153 = 4036 := ⟨rfl, rfl⟩

/-- Genesis 22:7 (Pym 68, 2778). -/
def v1_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.He, .Alef, .Shin],
    [.Vav, .He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Alef, .Yod, .He],
    [.He, .Shin, .He],
    [.Lamed, .Ayin, .Lamed, .He]
  ]
theorem v1_154_pair : verseCount .Hebrew v1_154 = 68 ∧ verseTotal .Hebrew v1_154 = 2778 := ⟨rfl, rfl⟩

/-- Genesis 22:8 (Pym 45, 1855). -/
def v1_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Yod, .Resh, .Alef, .He],
    [.Lamed, .Vav],
    [.He, .Shin, .He],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav]
  ]
theorem v1_155_pair : verseCount .Hebrew v1_155 = 45 ∧ verseTotal .Hebrew v1_155 = 1855 := ⟨rfl, rfl⟩

/-- Genesis 22:9 (Pym 93, 5359). -/
def v1_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Ayin, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Qof, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v1_156_pair : verseCount .Hebrew v1_156 = 93 ∧ verseTotal .Hebrew v1_156 = 5359 := ⟨rfl, rfl⟩

/-- Genesis 22:10 (Pym 36, 2850). -/
def v1_157 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Mem, .Alef, .Kaf, .Lamed, .Tav],
    [.Lamed, .Shin, .Het, .Tet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_157_pair : verseCount .Hebrew v1_157 = 36 ∧ verseTotal .Hebrew v1_157 = 2850 := ⟨rfl, rfl⟩

/-- Genesis 22:11 (Pym 48, 2091). -/
def v1_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v1_158_pair : verseCount .Hebrew v1_158 = 48 ∧ verseTotal .Hebrew v1_158 = 2091 := ⟨rfl, rfl⟩

/-- Genesis 22:12 (Pym 79, 5914). -/
def v1_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Het, .Shin, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Het, .Yod, .Dalet, .KafFinal],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v1_159_pair : verseCount .Hebrew v1_159 = 79 ∧ verseTotal .Hebrew v1_159 = 5914 := ⟨rfl, rfl⟩

/-- Genesis 22:13 (Pym 79, 4176). -/
def v1_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Lamed],
    [.Alef, .Het, .Resh],
    [.Nun, .Alef, .Het, .Zayin],
    [.Bet, .Samekh, .Bet, .KafFinal],
    [.Bet, .Qof, .Resh, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Lamed, .Ayin, .Lamed, .He],
    [.Tav, .Het, .Tav],
    [.Bet, .Nun, .Vav]
  ]
theorem v1_160_pair : verseCount .Hebrew v1_160 = 79 ∧ verseTotal .Hebrew v1_160 = 4176 := ⟨rfl, rfl⟩

/-- Genesis 22:14 (Pym 51, 2617). -/
def v1_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Alef, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .He, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Alef, .He]
  ]
theorem v1_161_pair : verseCount .Hebrew v1_161 = 51 ∧ verseTotal .Hebrew v1_161 = 2617 := ⟨rfl, rfl⟩

/-- Genesis 22:15 (Pym 31, 1958). -/
def v1_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Mem, .Lamed, .Alef, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Shin, .Nun, .Yod, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_162_pair : verseCount .Hebrew v1_162 = 31 ∧ verseTotal .Hebrew v1_162 = 1958 := ⟨rfl, rfl⟩

/-- Genesis 22:16 (Pym 60, 4979). -/
def v1_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Het, .Shin, .Kaf, .Tav],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Het, .Yod, .Dalet, .KafFinal]
  ]
theorem v1_163_pair : verseCount .Hebrew v1_163 = 60 ∧ verseTotal .Hebrew v1_163 = 4979 := ⟨rfl, rfl⟩

/-- Genesis 22:17 (Pym 70, 5411). -/
def v1_164 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Bet, .Resh, .Kaf, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .He],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v1_164_pair : verseCount .Hebrew v1_164 = 70 ∧ verseTotal .Hebrew v1_164 = 5411 := ⟨rfl, rfl⟩

/-- Genesis 22:18 (Pym 36, 2938). -/
def v1_165 : VerseOf .Hebrew := [
    [.Vav, .He, .Tav, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Qof, .Lamed, .Yod]
  ]
theorem v1_165_pair : verseCount .Hebrew v1_165 = 36 ∧ verseTotal .Hebrew v1_165 = 2938 := ⟨rfl, rfl⟩

/-- Genesis 22:19 (Pym 54, 2944). -/
def v1_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Nun, .Ayin, .Resh, .Yod, .Vav],
    [.Vav, .Yod, .Qof, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_166_pair : verseCount .Hebrew v1_166 = 54 ∧ verseTotal .Hebrew v1_166 = 2944 := ⟨rfl, rfl⟩

/-- Genesis 22:20 (Pym 61, 1818). -/
def v1_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Mem, .Lamed, .Kaf, .He],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Lamed, .Nun, .Het, .Vav, .Resh],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v1_167_pair : verseCount .Hebrew v1_167 = 61 ∧ verseTotal .Hebrew v1_167 = 1818 := ⟨rfl, rfl⟩

/-- Genesis 22:21 (Pym 33, 2080). -/
def v1_168 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.Ayin, .Vav, .TsadiFinal],
    [.Bet, .Kaf, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Vav, .Zayin],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Qof, .Mem, .Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_168_pair : verseCount .Hebrew v1_168 = 33 ∧ verseTotal .Hebrew v1_168 = 2080 := ⟨rfl, rfl⟩

/-- Genesis 22:22 (Pym 34, 3357). -/
def v1_169 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Shin, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Het, .Zayin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Pe, .Lamed, .Dalet, .Shin],
    [.Vav, .Alef, .Tav],
    [.Yod, .Dalet, .Lamed, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Vav, .Alef, .Lamed]
  ]
theorem v1_169_pair : verseCount .Hebrew v1_169 = 34 ∧ verseTotal .Hebrew v1_169 = 3357 := ⟨rfl, rfl⟩

/-- Genesis 22:23 (Pym 43, 2333). -/
def v1_170 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Shin, .Mem, .Nun, .He],
    [.Alef, .Lamed, .He],
    [.Yod, .Lamed, .Dalet, .He],
    [.Mem, .Lamed, .Kaf, .He],
    [.Lamed, .Nun, .Het, .Vav, .Resh],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_170_pair : verseCount .Hebrew v1_170 = 43 ∧ verseTotal .Hebrew v1_170 = 2333 := ⟨rfl, rfl⟩

/-- Genesis 22:24 (Pym 49, 4068). -/
def v1_171 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Vav],
    [.Vav, .Shin, .Mem, .He],
    [.Resh, .Alef, .Vav, .Mem, .He],
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Tav],
    [.Tet, .Bet, .Het],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Het, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Het, .Shin],
    [.Vav, .Alef, .Tav],
    [.Mem, .Ayin, .Kaf, .He]
  ]
theorem v1_171_pair : verseCount .Hebrew v1_171 = 49 ∧ verseTotal .Hebrew v1_171 = 4068 := ⟨rfl, rfl⟩

/-- Genesis 23:1 (Pym 43, 3623). -/
def v1_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Het, .Yod, .Yod],
    [.Shin, .Resh, .He],
    [.Mem, .Alef, .He],
    [.Shin, .Nun, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Shin, .Resh, .He]
  ]
theorem v1_172_pair : verseCount .Hebrew v1_172 = 43 ∧ verseTotal .Hebrew v1_172 = 3623 := ⟨rfl, rfl⟩

/-- Genesis 23:2 (Pym 55, 4536). -/
def v1_173 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .Tav],
    [.Shin, .Resh, .He],
    [.Bet, .Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Vav, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Samekh, .Pe, .Dalet],
    [.Lamed, .Shin, .Resh, .He],
    [.Vav, .Lamed, .Bet, .Kaf, .Tav, .He]
  ]
theorem v1_173_pair : verseCount .Hebrew v1_173 = 55 ∧ verseTotal .Hebrew v1_173 = 4536 := ⟨rfl, rfl⟩

/-- Genesis 23:3 (Pym 34, 2124). -/
def v1_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Tav, .Vav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_174_pair : verseCount .Hebrew v1_174 = 34 ∧ verseTotal .Hebrew v1_174 = 2124 := ⟨rfl, rfl⟩

/-- Genesis 23:4 (Pym 45, 3526). -/
def v1_175 : VerseOf .Hebrew := [
    [.Gimel, .Resh],
    [.Vav, .Tav, .Vav, .Shin, .Bet],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Tav, .Nun, .Vav],
    [.Lamed, .Yod],
    [.Alef, .Het, .Zayin, .Tav],
    [.Qof, .Bet, .Resh],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .Alef, .Qof, .Bet, .Resh, .He],
    [.Mem, .Tav, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod]
  ]
theorem v1_175_pair : verseCount .Hebrew v1_175 = 45 ∧ verseTotal .Hebrew v1_175 = 3526 := ⟨rfl, rfl⟩

/-- Genesis 23:5 (Pym 23, 1568). -/
def v1_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_176_pair : verseCount .Hebrew v1_176 = 23 ∧ verseTotal .Hebrew v1_176 = 1568 := ⟨rfl, rfl⟩

/-- Genesis 23:6 (Pym 75, 5805). -/
def v1_177 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Nun, .Shin, .Yod, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Bet, .Tav, .Vav, .Kaf, .Nun, .Vav],
    [.Bet, .Mem, .Bet, .Het, .Resh],
    [.Qof, .Bet, .Resh, .Yod, .Nun, .Vav],
    [.Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tav, .KafFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Nun, .Vav],
    [.Alef, .Tav],
    [.Qof, .Bet, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .He],
    [.Mem, .Mem, .KafFinal],
    [.Mem, .Qof, .Bet, .Resh],
    [.Mem, .Tav, .KafFinal]
  ]
theorem v1_177_pair : verseCount .Hebrew v1_177 = 75 ∧ verseTotal .Hebrew v1_177 = 5805 := ⟨rfl, rfl⟩

/-- Genesis 23:7 (Pym 28, 2070). -/
def v1_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Het, .Tav]
  ]
theorem v1_178_pair : verseCount .Hebrew v1_178 = 28 ∧ verseTotal .Hebrew v1_178 = 2070 := ⟨rfl, rfl⟩

/-- Genesis 23:8 (Pym 61, 5008). -/
def v1_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Lamed, .Qof, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tav, .Yod],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Pe, .Gimel, .Ayin, .Vav],
    [.Lamed, .Yod],
    [.Bet, .Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Het, .Resh]
  ]
theorem v1_179_pair : verseCount .Hebrew v1_179 = 61 ∧ verseTotal .Hebrew v1_179 = 5008 := ⟨rfl, rfl⟩

/-- Genesis 23:9 (Pym 62, 5371). -/
def v1_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Resh, .Tav],
    [.He, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.Shin, .Dalet, .He, .Vav],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Tav, .Vav, .Kaf, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .Tav],
    [.Qof, .Bet, .Resh]
  ]
theorem v1_180_pair : verseCount .Hebrew v1_180 = 62 ∧ verseTotal .Hebrew v1_180 = 5371 := ⟨rfl, rfl⟩

/-- Genesis 23:10 (Pym 65, 4996). -/
def v1_181 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Bet, .Alef, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_181_pair : verseCount .Hebrew v1_181 = 65 ∧ verseTotal .Hebrew v1_181 = 4996 := ⟨rfl, rfl⟩

/-- Genesis 23:11 (Pym 63, 5569). -/
def v1_182 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Lamed, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Yod],
    [.Nun, .Tav, .Tav, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Qof, .Bet, .Resh],
    [.Mem, .Tav, .KafFinal]
  ]
theorem v1_182_pair : verseCount .Hebrew v1_182 = 63 ∧ verseTotal .Hebrew v1_182 = 5569 := ⟨rfl, rfl⟩

/-- Genesis 23:12 (Pym 21, 1554). -/
def v1_183 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_183_pair : verseCount .Hebrew v1_183 = 21 ∧ verseTotal .Hebrew v1_183 = 1554 := ⟨rfl, rfl⟩

/-- Genesis 23:13 (Pym 72, 5472). -/
def v1_184 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Vav],
    [.Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Nun, .Tav, .Tav, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.He, .Shin, .Dalet, .He],
    [.Qof, .Het],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Qof, .Bet, .Resh, .He],
    [.Alef, .Tav],
    [.Mem, .Tav, .Yod],
    [.Shin, .Mem, .He]
  ]
theorem v1_184_pair : verseCount .Hebrew v1_184 = 72 ∧ verseTotal .Hebrew v1_184 = 5472 := ⟨rfl, rfl⟩

/-- Genesis 23:14 (Pym 22, 1498). -/
def v1_185 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_185_pair : verseCount .Hebrew v1_185 = 22 ∧ verseTotal .Hebrew v1_185 = 1498 := ⟨rfl, rfl⟩

/-- Genesis 23:15 (Pym 48, 3516). -/
def v1_186 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Tav],
    [.Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Bet, .Yod, .Nun, .Yod],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Tav],
    [.Mem, .Tav, .KafFinal],
    [.Qof, .Bet, .Resh]
  ]
theorem v1_186_pair : verseCount .Hebrew v1_186 = 48 ∧ verseTotal .Hebrew v1_186 = 3516 := ⟨rfl, rfl⟩

/-- Genesis 23:16 (Pym 75, 5928). -/
def v1_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Shin, .Qof, .Lamed],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Ayin, .Pe, .Resh, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Shin, .Qof, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Samekh, .Het, .Resh]
  ]
theorem v1_187_pair : verseCount .Hebrew v1_187 = 75 ∧ verseTotal .Hebrew v1_187 = 5928 := ⟨rfl, rfl⟩

/-- Genesis 23:17 (Pym 74, 5351). -/
def v1_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Shin, .Dalet, .He],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Bet, .Lamed, .Vav],
    [.Samekh, .Bet, .Yod, .Bet]
  ]
theorem v1_188_pair : verseCount .Hebrew v1_188 = 74 ∧ verseTotal .Hebrew v1_188 = 5351 := ⟨rfl, rfl⟩

/-- Genesis 23:18 (Pym 34, 2064). -/
def v1_189 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Mem, .Qof, .Nun, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Bet, .Alef, .Yod],
    [.Shin, .Ayin, .Resh],
    [.Ayin, .Yod, .Resh, .Vav]
  ]
theorem v1_189_pair : verseCount .Hebrew v1_189 = 34 ∧ verseTotal .Hebrew v1_189 = 2064 := ⟨rfl, rfl⟩

/-- Genesis 23:19 (Pym 64, 4970). -/
def v1_190 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Qof, .Bet, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Tav],
    [.Shin, .Dalet, .He],
    [.He, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef],
    [.He, .Vav, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_190_pair : verseCount .Hebrew v1_190 = 64 ∧ verseTotal .Hebrew v1_190 = 4970 := ⟨rfl, rfl⟩

/-- Genesis 23:20 (Pym 41, 3242). -/
def v1_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Vav],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .Alef, .Het, .Zayin, .Tav],
    [.Qof, .Bet, .Resh],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav]
  ]
theorem v1_191_pair : verseCount .Hebrew v1_191 = 41 ∧ verseTotal .Hebrew v1_191 = 3242 := ⟨rfl, rfl⟩

/-- Genesis 24:1 (Pym 34, 1471). -/
def v1_192 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Kaf, .Lamed]
  ]
theorem v1_192_pair : verseCount .Hebrew v1_192 = 34 ∧ verseTotal .Hebrew v1_192 = 1471 := ⟨rfl, rfl⟩

/-- Genesis 24:2 (Pym 50, 3640). -/
def v1_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Yod, .Tav, .Vav],
    [.He, .Mem, .Shin, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Yod, .MemFinal],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Tav, .Het, .Tav],
    [.Yod, .Resh, .Kaf, .Yod]
  ]
theorem v1_193_pair : verseCount .Hebrew v1_193 = 50 ∧ verseTotal .Hebrew v1_193 = 3640 := ⟨rfl, rfl⟩

/-- Genesis 24:3 (Pym 72, 4577). -/
def v1_194 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Bet, .Yod, .Ayin, .KafFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Qof, .Resh, .Bet, .Vav]
  ]
theorem v1_194_pair : verseCount .Hebrew v1_194 = 72 ∧ verseTotal .Hebrew v1_194 = 4577 := ⟨rfl, rfl⟩

/-- Genesis 24:4 (Pym 37, 2519). -/
def v1_195 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Resh, .Tsadi, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_195_pair : verseCount .Hebrew v1_195 = 37 ∧ verseTotal .Hebrew v1_195 = 2519 := ⟨rfl, rfl⟩

/-- Genesis 24:5 (Pym 74, 5428). -/
def v1_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Bet, .He],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .He, .Shin, .Bet],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Bet, .Nun, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v1_196_pair : verseCount .Hebrew v1_196 = 74 ∧ verseTotal .Hebrew v1_196 = 5428 := ⟨rfl, rfl⟩

/-- Genesis 24:6 (Pym 34, 2797). -/
def v1_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Shin, .Mem, .Resh],
    [.Lamed, .KafFinal],
    [.Pe, .NunFinal],
    [.Tav, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .He]
  ]
theorem v1_197_pair : verseCount .Hebrew v1_197 = 34 ∧ verseTotal .Hebrew v1_197 = 2797 := ⟨rfl, rfl⟩

/-- Genesis 24:7 (Pym 112, 8308). -/
def v1_198 : VerseOf .Hebrew := [
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Vav, .Alef],
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Shin, .MemFinal]
  ]
theorem v1_198_pair : verseCount .Hebrew v1_198 = 112 ∧ verseTotal .Hebrew v1_198 = 8308 := ⟨rfl, rfl⟩

/-- Genesis 24:8 (Pym 51, 5153). -/
def v1_199 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Alef, .Bet, .He],
    [.He, .Alef, .Shin, .He],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Vav, .Nun, .Qof, .Yod, .Tav],
    [.Mem, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Resh, .Qof],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Bet],
    [.Shin, .Mem, .He]
  ]
theorem v1_199_pair : verseCount .Hebrew v1_199 = 51 ∧ verseTotal .Hebrew v1_199 = 5153 := ⟨rfl, rfl⟩

/-- Genesis 24:9 (Pym 45, 2967). -/
def v1_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Tav, .Het, .Tav],
    [.Yod, .Resh, .KafFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v1_200_pair : verseCount .Hebrew v1_200 = 45 ∧ verseTotal .Hebrew v1_200 = 2967 := ⟨rfl, rfl⟩

/-- Genesis 24:10 (Pym 73, 2703). -/
def v1_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Ayin, .Bet, .Dalet],
    [.Ayin, .Shin, .Resh, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Mem, .Gimel, .Mem, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Alef, .Dalet, .Nun, .Yod, .Vav],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Alef, .Resh, .MemFinal],
    [.Nun, .He, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Nun, .Het, .Vav, .Resh]
  ]
theorem v1_201_pair : verseCount .Hebrew v1_201 = 73 ∧ verseTotal .Hebrew v1_201 = 2703 := ⟨rfl, rfl⟩

/-- Genesis 24:11 (Pym 45, 3620). -/
def v1_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Alef, .Resh],
    [.He, .Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Lamed, .Ayin, .Tav],
    [.Tsadi, .Alef, .Tav],
    [.He, .Shin, .Alef, .Bet, .Tav]
  ]
theorem v1_202_pair : verseCount .Hebrew v1_202 = 45 ∧ verseTotal .Hebrew v1_202 = 3620 := ⟨rfl, rfl⟩

/-- Genesis 24:12 (Pym 54, 2110). -/
def v1_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Qof, .Resh, .He],
    [.Nun, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_203_pair : verseCount .Hebrew v1_203 = 54 ∧ verseTotal .Hebrew v1_203 = 2110 := ⟨rfl, rfl⟩

/-- Genesis 24:13 (Pym 43, 2642). -/
def v1_204 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Lamed, .Shin, .Alef, .Bet],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_204_pair : verseCount .Hebrew v1_204 = 43 ∧ verseTotal .Hebrew v1_204 = 2642 := ⟨rfl, rfl⟩

/-- Genesis 24:14 (Pym 89, 5833). -/
def v1_205 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Tet, .Yod],
    [.Nun, .Alef],
    [.Kaf, .Dalet, .KafFinal],
    [.Vav, .Alef, .Shin, .Tav, .He],
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Shin, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Qof, .He],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .Het, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Bet, .He],
    [.Alef, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Het, .Samekh, .Dalet],
    [.Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_205_pair : verseCount .Hebrew v1_205 = 89 ∧ verseTotal .Hebrew v1_205 = 5833 := ⟨rfl, rfl⟩

/-- Genesis 24:15 (Pym 73, 4355). -/
def v1_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Tet, .Resh, .MemFinal],
    [.Kaf, .Lamed, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Bet, .Qof, .He],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .He],
    [.Alef, .Shin, .Tav],
    [.Nun, .Het, .Vav, .Resh],
    [.Alef, .Het, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Kaf, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .He]
  ]
theorem v1_206_pair : verseCount .Hebrew v1_206 = 73 ∧ verseTotal .Hebrew v1_206 = 4355 := ⟨rfl, rfl⟩

/-- Genesis 24:16 (Pym 51, 3675). -/
def v1_207 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .Ayin, .Resh],
    [.Tet, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Tav, .Vav, .Lamed, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .He],
    [.Vav, .Tav, .Resh, .Dalet],
    [.He, .Ayin, .Yod, .Nun, .He],
    [.Vav, .Tav, .Mem, .Lamed, .Alef],
    [.Kaf, .Dalet, .He],
    [.Vav, .Tav, .Ayin, .Lamed]
  ]
theorem v1_207_pair : verseCount .Hebrew v1_207 = 51 ∧ verseTotal .Hebrew v1_207 = 3675 := ⟨rfl, rfl⟩

/-- Genesis 24:17 (Pym 39, 1853). -/
def v1_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.He, .Ayin, .Bet, .Dalet],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Mem, .Yod, .Alef, .Yod, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Dalet, .KafFinal]
  ]
theorem v1_208_pair : verseCount .Hebrew v1_208 = 39 ∧ verseTotal .Hebrew v1_208 = 1853 := ⟨rfl, rfl⟩

/-- Genesis 24:18 (Pym 35, 3643). -/
def v1_209 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Tav, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Resh, .Dalet],
    [.Kaf, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .He],
    [.Vav, .Tav, .Shin, .Qof, .He, .Vav]
  ]
theorem v1_209_pair : verseCount .Hebrew v1_209 = 35 ∧ verseTotal .Hebrew v1_209 = 3643 := ⟨rfl, rfl⟩

/-- Genesis 24:19 (Pym 38, 3725). -/
def v1_210 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .Lamed],
    [.Lamed, .He, .Shin, .Qof, .Tav, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Gimel, .MemFinal],
    [.Lamed, .Gimel, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Alef, .Bet],
    [.Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Kaf, .Lamed, .Vav],
    [.Lamed, .Shin, .Tav, .Tav]
  ]
theorem v1_210_pair : verseCount .Hebrew v1_210 = 38 ∧ verseTotal .Hebrew v1_210 = 3725 := ⟨rfl, rfl⟩

/-- Genesis 24:20 (Pym 48, 4418). -/
def v1_211 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Ayin, .Resh],
    [.Kaf, .Dalet, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Qof, .Tav],
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.He, .Bet, .Alef, .Resh],
    [.Lamed, .Shin, .Alef, .Bet],
    [.Vav, .Tav, .Shin, .Alef, .Bet],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Mem, .Lamed, .Yod, .Vav]
  ]
theorem v1_211_pair : verseCount .Hebrew v1_211 = 48 ∧ verseTotal .Hebrew v1_211 = 4418 := ⟨rfl, rfl⟩

/-- Genesis 24:21 (Pym 39, 2641). -/
def v1_212 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Yod, .Shin],
    [.Mem, .Shin, .Tav, .Alef, .He],
    [.Lamed, .He],
    [.Mem, .Het, .Resh, .Yod, .Shin],
    [.Lamed, .Dalet, .Ayin, .Tav],
    [.He, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v1_212_pair : verseCount .Hebrew v1_212 = 39 ∧ verseTotal .Hebrew v1_212 = 2641 := ⟨rfl, rfl⟩

/-- Genesis 24:22 (Pym 72, 4859). -/
def v1_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .Vav],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Alef, .Yod, .Shin],
    [.Nun, .Zayin, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Bet, .Qof, .Ayin],
    [.Mem, .Shin, .Qof, .Lamed, .Vav],
    [.Vav, .Shin, .Nun, .Yod],
    [.Tsadi, .Mem, .Yod, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .He],
    [.Ayin, .Shin, .Resh, .He],
    [.Zayin, .He, .Bet],
    [.Mem, .Shin, .Qof, .Lamed, .MemFinal]
  ]
theorem v1_213_pair : verseCount .Hebrew v1_213 = 72 ∧ verseTotal .Hebrew v1_213 = 4859 := ⟨rfl, rfl⟩

/-- Genesis 24:23 (Pym 41, 2385). -/
def v1_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Tav],
    [.Mem, .Yod],
    [.Alef, .Tav],
    [.He, .Gimel, .Yod, .Dalet, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.He, .Yod, .Shin],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Nun, .Vav],
    [.Lamed, .Lamed, .Yod, .NunFinal]
  ]
theorem v1_214_pair : verseCount .Hebrew v1_214 = 41 ∧ verseTotal .Hebrew v1_214 = 2385 := ⟨rfl, rfl⟩

/-- Genesis 24:24 (Pym 38, 2607). -/
def v1_215 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Tav],
    [.Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Nun, .Het, .Vav, .Resh]
  ]
theorem v1_215_pair : verseCount .Hebrew v1_215 = 38 ∧ verseTotal .Hebrew v1_215 = 2607 := ⟨rfl, rfl⟩

/-- Genesis 24:25 (Pym 37, 2132). -/
def v1_216 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Gimel, .MemFinal],
    [.Tav, .Bet, .NunFinal],
    [.Gimel, .MemFinal],
    [.Mem, .Samekh, .Pe, .Vav, .Alef],
    [.Resh, .Bet],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Gimel, .MemFinal],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Lamed, .Vav, .NunFinal]
  ]
theorem v1_216_pair : verseCount .Hebrew v1_216 = 37 ∧ verseTotal .Hebrew v1_216 = 2132 := ⟨rfl, rfl⟩

/-- Genesis 24:26 (Pym 19, 1222). -/
def v1_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Dalet],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_217_pair : verseCount .Hebrew v1_217 = 19 ∧ verseTotal .Hebrew v1_217 = 1222 := ⟨rfl, rfl⟩

/-- Genesis 24:27 (Pym 76, 3174). -/
def v1_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Ayin, .Zayin, .Bet],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Vav],
    [.Mem, .Ayin, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Nun, .Het, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_218_pair : verseCount .Hebrew v1_218 = 76 ∧ verseTotal .Hebrew v1_218 = 3174 := ⟨rfl, rfl⟩

/-- Genesis 24:28 (Pym 29, 2239). -/
def v1_219 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Resh, .TsadiFinal],
    [.He, .Nun, .Ayin, .Resh],
    [.Vav, .Tav, .Gimel, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Mem, .He],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v1_219_pair : verseCount .Hebrew v1_219 = 29 ∧ verseTotal .Hebrew v1_219 = 2239 := ⟨rfl, rfl⟩

/-- Genesis 24:29 (Pym 39, 1801). -/
def v1_220 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Bet, .Qof, .He],
    [.Alef, .Het],
    [.Vav, .Shin, .Mem, .Vav],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Yod, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .NunFinal]
  ]
theorem v1_220_pair : verseCount .Hebrew v1_220 = 39 ∧ verseTotal .Hebrew v1_220 = 1801 := ⟨rfl, rfl⟩

/-- Genesis 24:30 (Pym 99, 5939). -/
def v1_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Tav],
    [.Alef, .Tav],
    [.He, .Nun, .Zayin, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tsadi, .Mem, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Het, .Tav, .Vav],
    [.Vav, .Kaf, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Het, .Tav, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .NunFinal]
  ]
theorem v1_221_pair : verseCount .Hebrew v1_221 = 99 ∧ verseTotal .Hebrew v1_221 = 5939 := ⟨rfl, rfl⟩

/-- Genesis 24:31 (Pym 52, 2614). -/
def v1_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Vav, .Alef],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.Tav, .Ayin, .Mem, .Dalet],
    [.Bet, .Het, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Pe, .Nun, .Yod, .Tav, .Yod],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Gimel, .Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_222_pair : verseCount .Hebrew v1_222 = 52 ∧ verseTotal .Hebrew v1_222 = 2614 := ⟨rfl, rfl⟩

/-- Genesis 24:32 (Pym 73, 4889). -/
def v1_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Bet, .Yod, .Tav, .He],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Tav, .Bet, .NunFinal],
    [.Vav, .Mem, .Samekh, .Pe, .Vav, .Alef],
    [.Lamed, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Het, .TsadiFinal],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v1_223_pair : verseCount .Hebrew v1_223 = 73 ∧ verseTotal .Hebrew v1_223 = 4889 := ⟨rfl, rfl⟩

/-- Genesis 24:33 (Pym 45, 2372). -/
def v1_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Shin, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Kaf, .Lamed],
    [.Ayin, .Dalet],
    [.Alef, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Dalet, .Bet, .Resh]
  ]
theorem v1_224_pair : verseCount .Hebrew v1_224 = 45 ∧ verseTotal .Hebrew v1_224 = 2372 := ⟨rfl, rfl⟩

/-- Genesis 24:34 (Pym 17, 662). -/
def v1_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod]
  ]
theorem v1_225_pair : verseCount .Hebrew v1_225 = 17 ∧ verseTotal .Hebrew v1_225 = 662 := ⟨rfl, rfl⟩

/-- Genesis 24:35 (Pym 65, 3304). -/
def v1_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .He],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Qof, .Resh],
    [.Vav, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Shin, .Pe, .Het, .Tav],
    [.Vav, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Resh, .Yod, .MemFinal]
  ]
theorem v1_226_pair : verseCount .Hebrew v1_226 = 65 ∧ verseTotal .Hebrew v1_226 = 3304 := ⟨rfl, rfl⟩

/-- Genesis 24:36 (Pym 45, 4129). -/
def v1_227 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Shin, .Resh, .He],
    [.Alef, .Shin, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Bet, .NunFinal],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Zayin, .Qof, .Nun, .Tav, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav]
  ]
theorem v1_227_pair : verseCount .Hebrew v1_227 = 45 ∧ verseTotal .Hebrew v1_227 = 4129 := ⟨rfl, rfl⟩

/-- Genesis 24:37 (Pym 53, 3617). -/
def v1_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Nun, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Yod, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v1_228_pair : verseCount .Hebrew v1_228 = 53 ∧ verseTotal .Hebrew v1_228 = 3617 := ⟨rfl, rfl⟩

/-- Genesis 24:38 (Pym 36, 2795). -/
def v1_229 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Yod],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod]
  ]
theorem v1_229_pair : verseCount .Hebrew v1_229 = 36 ∧ verseTotal .Hebrew v1_229 = 2795 := ⟨rfl, rfl⟩

/-- Genesis 24:39 (Pym 26, 1395). -/
def v1_230 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Lamed, .KafFinal],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Het, .Resh, .Yod]
  ]
theorem v1_230_pair : verseCount .Hebrew v1_230 = 26 ∧ verseTotal .Hebrew v1_230 = 1395 := ⟨rfl, rfl⟩

/-- Genesis 24:40 (Pym 76, 5421). -/
def v1_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .He, .Lamed, .Kaf, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .Alef, .Kaf, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Lamed, .Qof, .Het, .Tav],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Mem, .Shin, .Pe, .Het, .Tav, .Yod],
    [.Vav, .Mem, .Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_231_pair : verseCount .Hebrew v1_231 = 76 ∧ verseTotal .Hebrew v1_231 = 5421 := ⟨rfl, rfl⟩

/-- Genesis 24:41 (Pym 49, 4018). -/
def v1_232 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Tav, .Nun, .Qof, .He],
    [.Mem, .Alef, .Lamed, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Nun, .Qof, .Yod],
    [.Mem, .Alef, .Lamed, .Tav, .Yod]
  ]
theorem v1_232_pair : verseCount .Hebrew v1_232 = 49 ∧ verseTotal .Hebrew v1_232 = 4018 := ⟨rfl, rfl⟩

/-- Genesis 24:42 (Pym 65, 2455). -/
def v1_233 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Alef],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .NunFinal],
    [.Vav, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .KafFinal],
    [.Nun, .Alef],
    [.Mem, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_233_pair : verseCount .Hebrew v1_233 = 65 ∧ verseTotal .Hebrew v1_233 = 2455 := ⟨rfl, rfl⟩

/-- Genesis 24:43 (Pym 65, 3145). -/
def v1_234 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Ayin, .Lamed, .Mem, .He],
    [.He, .Yod, .Tsadi, .Alef, .Tav],
    [.Lamed, .Shin, .Alef, .Bet],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Shin, .Qof, .Yod, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Kaf, .Dalet, .KafFinal]
  ]
theorem v1_234_pair : verseCount .Hebrew v1_234 = 65 ∧ verseTotal .Hebrew v1_234 = 3145 := ⟨rfl, rfl⟩

/-- Genesis 24:44 (Pym 54, 2973). -/
def v1_235 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .He],
    [.Shin, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Gimel, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Alef, .Bet],
    [.He, .Vav, .Alef],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_235_pair : verseCount .Hebrew v1_235 = 54 ∧ verseTotal .Hebrew v1_235 = 2973 := ⟨rfl, rfl⟩

/-- Genesis 24:45 (Pym 71, 4327). -/
def v1_236 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Tet, .Resh, .MemFinal],
    [.Alef, .Kaf, .Lamed, .He],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Vav, .He, .Nun, .He],
    [.Resh, .Bet, .Qof, .He],
    [.Yod, .Tsadi, .Alef, .Tav],
    [.Vav, .Kaf, .Dalet, .He],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .He],
    [.Vav, .Tav, .Resh, .Dalet],
    [.He, .Ayin, .Yod, .Nun, .He],
    [.Vav, .Tav, .Shin, .Alef, .Bet],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Shin, .Qof, .Yod, .Nun, .Yod],
    [.Nun, .Alef]
  ]
theorem v1_236_pair : verseCount .Hebrew v1_236 = 71 ∧ verseTotal .Hebrew v1_236 = 4327 := ⟨rfl, rfl⟩

/-- Genesis 24:46 (Pym 56, 5055). -/
def v1_237 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Mem, .He, .Resh],
    [.Vav, .Tav, .Vav, .Resh, .Dalet],
    [.Kaf, .Dalet, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Shin, .Tav, .He],
    [.Vav, .Gimel, .MemFinal],
    [.Gimel, .Mem, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Qof, .He],
    [.Vav, .Alef, .Shin, .Tav],
    [.Vav, .Gimel, .MemFinal],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.He, .Shin, .Qof, .Tav, .He]
  ]
theorem v1_237_pair : verseCount .Hebrew v1_237 = 56 ∧ verseTotal .Hebrew v1_237 = 5055 := ⟨rfl, rfl⟩

/-- Genesis 24:47 (Pym 76, 5298). -/
def v1_238 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Alef, .Lamed],
    [.Alef, .Tav, .He],
    [.Vav, .Alef, .Mem, .Resh],
    [.Bet, .Tav],
    [.Mem, .Yod],
    [.Alef, .Tav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Bet, .Tav],
    [.Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Het, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.Lamed, .Vav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Shin, .MemFinal],
    [.He, .Nun, .Zayin, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .He],
    [.Vav, .He, .Tsadi, .Mem, .Yod, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .He]
  ]
theorem v1_238_pair : verseCount .Hebrew v1_238 = 76 ∧ verseTotal .Hebrew v1_238 = 5298 := ⟨rfl, rfl⟩

/-- Genesis 24:48 (Pym 74, 4712). -/
def v1_239 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Dalet],
    [.Vav, .Alef, .Shin, .Tav, .Het, .Vav, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Alef, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Het, .Nun, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Alef, .Mem, .Tav],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Bet, .Tav],
    [.Alef, .Het, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Lamed, .Bet, .Nun, .Vav]
  ]
theorem v1_239_pair : verseCount .Hebrew v1_239 = 74 ∧ verseTotal .Hebrew v1_239 = 4712 := ⟨rfl, rfl⟩

/-- Genesis 24:49 (Pym 65, 3341). -/
def v1_240 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Shin, .Kaf, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav],
    [.Alef, .Tav],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Pe, .Nun, .He],
    [.Ayin, .Lamed],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Alef, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Mem, .Alef, .Lamed]
  ]
theorem v1_240_pair : verseCount .Hebrew v1_240 = 65 ∧ verseTotal .Hebrew v1_240 = 3341 := ⟨rfl, rfl⟩

/-- Genesis 24:50 (Pym 51, 2002). -/
def v1_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Lamed, .Bet, .NunFinal],
    [.Vav, .Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Yod, .He, .Vav, .He],
    [.Yod, .Tsadi, .Alef],
    [.He, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Ayin],
    [.Alef, .Vav],
    [.Tet, .Vav, .Bet]
  ]
theorem v1_241_pair : verseCount .Hebrew v1_241 = 51 ∧ verseTotal .Hebrew v1_241 = 2002 := ⟨rfl, rfl⟩

/-- Genesis 24:51 (Pym 43, 2368). -/
def v1_242 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Resh, .Bet, .Qof, .He],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Qof, .Het],
    [.Vav, .Lamed, .KafFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Shin, .He],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Dalet, .Nun, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_242_pair : verseCount .Hebrew v1_242 = 43 ∧ verseTotal .Hebrew v1_242 = 2368 := ⟨rfl, rfl⟩

/-- Genesis 24:52 (Pym 42, 3030). -/
def v1_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Yod, .He, .Vav, .He]
  ]
theorem v1_243_pair : verseCount .Hebrew v1_243 = 42 ∧ verseTotal .Hebrew v1_243 = 3030 := ⟨rfl, rfl⟩

/-- Genesis 24:53 (Pym 56, 2501). -/
def v1_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Tsadi, .Alef],
    [.He, .Ayin, .Bet, .Dalet],
    [.Kaf, .Lamed, .Yod],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Zayin, .He, .Bet],
    [.Vav, .Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Resh, .Bet, .Qof, .He],
    [.Vav, .Mem, .Gimel, .Dalet, .Nun, .Tav],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Alef, .Het, .Yod, .He],
    [.Vav, .Lamed, .Alef, .Mem, .He]
  ]
theorem v1_244_pair : verseCount .Hebrew v1_244 = 56 ∧ verseTotal .Hebrew v1_244 = 2501 := ⟨rfl, rfl⟩

/-- Genesis 24:54 (Pym 58, 3170). -/
def v1_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Qof, .Vav, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_245_pair : verseCount .Hebrew v1_245 = 58 ∧ verseTotal .Hebrew v1_245 = 3170 := ⟨rfl, rfl⟩

/-- Genesis 24:55 (Pym 40, 3159). -/
def v1_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Mem, .He],
    [.Tav, .Shin, .Bet],
    [.He, .Nun, .Ayin, .Resh],
    [.Alef, .Tav, .Nun, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav],
    [.Ayin, .Shin, .Vav, .Resh],
    [.Alef, .Het, .Resh],
    [.Tav, .Lamed, .KafFinal]
  ]
theorem v1_246_pair : verseCount .Hebrew v1_246 = 40 ∧ verseTotal .Hebrew v1_246 = 3159 := ⟨rfl, rfl⟩

/-- Genesis 24:56 (Pym 49, 2360). -/
def v1_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Alef, .Het, .Resh, .Vav],
    [.Alef, .Tav, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Tsadi, .Lamed, .Yod, .Het],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Shin, .Lamed, .Het, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Lamed, .Kaf, .He],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod]
  ]
theorem v1_247_pair : verseCount .Hebrew v1_247 = 49 ∧ verseTotal .Hebrew v1_247 = 2360 := ⟨rfl, rfl⟩

/-- Genesis 24:57 (Pym 25, 1852). -/
def v1_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Qof, .Resh, .Alef],
    [.Lamed, .Nun, .Ayin, .Resh],
    [.Vav, .Nun, .Shin, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Pe, .Yod, .He]
  ]
theorem v1_248_pair : verseCount .Hebrew v1_248 = 25 ∧ verseTotal .Hebrew v1_248 = 1852 := ⟨rfl, rfl⟩

/-- Genesis 24:58 (Pym 43, 2575). -/
def v1_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Resh, .Bet, .Qof, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Tav, .Lamed, .Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .KafFinal]
  ]
theorem v1_249_pair : verseCount .Hebrew v1_249 = 43 ∧ verseTotal .Hebrew v1_249 = 2575 := ⟨rfl, rfl⟩

/-- Genesis 24:59 (Pym 43, 4024). -/
def v1_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Het, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Nun, .Qof, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod, .Vav]
  ]
theorem v1_250_pair : verseCount .Hebrew v1_250 = 43 ∧ verseTotal .Hebrew v1_250 = 4024 := ⟨rfl, rfl⟩

/-- Genesis 24:60 (Pym 58, 4662). -/
def v1_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He],
    [.Alef, .Het, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Yod],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod],
    [.Resh, .Bet, .Bet, .He],
    [.Vav, .Yod, .Yod, .Resh, .Shin],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Shin, .Nun, .Alef, .Yod, .Vav]
  ]
theorem v1_251_pair : verseCount .Hebrew v1_251 = 58 ∧ verseTotal .Hebrew v1_251 = 4662 := ⟨rfl, rfl⟩

/-- Genesis 24:61 (Pym 62, 4530). -/
def v1_252 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .MemFinal],
    [.Resh, .Bet, .Qof, .He],
    [.Vav, .Nun, .Ayin, .Resh, .Tav, .Yod, .He],
    [.Vav, .Tav, .Resh, .Kaf, .Bet, .Nun, .He],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Tav, .Lamed, .Kaf, .Nun, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Qof, .Het],
    [.He, .Ayin, .Bet, .Dalet],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Vav, .Yod, .Lamed, .KafFinal]
  ]
theorem v1_252_pair : verseCount .Hebrew v1_252 = 62 ∧ verseTotal .Hebrew v1_252 = 4530 := ⟨rfl, rfl⟩

/-- Genesis 24:62 (Pym 36, 1417). -/
def v1_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Alef],
    [.Mem, .Bet, .Vav, .Alef],
    [.Bet, .Alef, .Resh],
    [.Lamed, .Het, .Yod],
    [.Resh, .Alef, .Yod],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Gimel, .Bet]
  ]
theorem v1_253_pair : verseCount .Hebrew v1_253 = 36 ∧ verseTotal .Hebrew v1_253 = 1417 := ⟨rfl, rfl⟩

/-- Genesis 24:63 (Pym 50, 2730). -/
def v1_254 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Shin, .Vav, .Het],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .Pe, .Nun, .Vav, .Tav],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal]
  ]
theorem v1_254_pair : verseCount .Hebrew v1_254 = 50 ∧ verseTotal .Hebrew v1_254 = 2730 := ⟨rfl, rfl⟩

/-- Genesis 24:64 (Pym 36, 3510). -/
def v1_255 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Alef],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He],
    [.Vav, .Tav, .Resh, .Alef],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Tav, .Pe, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed]
  ]
theorem v1_255_pair : verseCount .Hebrew v1_255 = 36 ∧ verseTotal .Hebrew v1_255 = 3510 := ⟨rfl, rfl⟩

/-- Genesis 24:65 (Pym 66, 4400). -/
def v1_256 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .Bet, .Dalet],
    [.Mem, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Lamed, .Zayin, .He],
    [.He, .He, .Lamed, .KafFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Ayin, .Bet, .Dalet],
    [.He, .Vav, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Tsadi, .Ayin, .Yod, .PeFinal],
    [.Vav, .Tav, .Tav, .Kaf, .Samekh]
  ]
theorem v1_256_pair : verseCount .Hebrew v1_256 = 66 ∧ verseTotal .Hebrew v1_256 = 4400 := ⟨rfl, rfl⟩

/-- Genesis 24:66 (Pym 30, 2263). -/
def v1_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Pe, .Resh],
    [.He, .Ayin, .Bet, .Dalet],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He]
  ]
theorem v1_257_pair : verseCount .Hebrew v1_257 = 30 ∧ verseTotal .Hebrew v1_257 = 2263 := ⟨rfl, rfl⟩

/-- Genesis 24:67 (Pym 62, 3072). -/
def v1_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .He],
    [.Yod, .Tsadi, .Het, .Qof],
    [.He, .Alef, .He, .Lamed, .He],
    [.Shin, .Resh, .He],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He],
    [.Vav, .Yod, .Alef, .He, .Bet, .He],
    [.Vav, .Yod, .Nun, .Het, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Mem, .Vav]
  ]
theorem v1_258_pair : verseCount .Hebrew v1_258 = 62 ∧ verseTotal .Hebrew v1_258 = 3072 := ⟨rfl, rfl⟩

/-- Genesis 25:1 (Pym 25, 1505). -/
def v1_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .PeFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Vav, .Shin, .Mem, .He],
    [.Qof, .Tet, .Vav, .Resh, .He]
  ]
theorem v1_259_pair : verseCount .Hebrew v1_259 = 25 ∧ verseTotal .Hebrew v1_259 = 1505 := ⟨rfl, rfl⟩

/-- Genesis 25:2 (Pym 45, 4593). -/
def v1_260 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Lamed, .Dalet],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Zayin, .Mem, .Resh, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Qof, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Shin, .Bet, .Qof],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Het]
  ]
theorem v1_260_pair : verseCount .Hebrew v1_260 = 45 ∧ verseTotal .Hebrew v1_260 = 4593 := ⟨rfl, rfl⟩

/-- Genesis 25:3 (Pym 47, 2901). -/
def v1_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Shin, .NunFinal],
    [.Yod, .Lamed, .Dalet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Alef],
    [.Vav, .Alef, .Tav],
    [.Dalet, .Dalet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Dalet, .Dalet, .NunFinal],
    [.He, .Yod, .Vav],
    [.Alef, .Shin, .Vav, .Resh, .MemFinal],
    [.Vav, .Lamed, .Tet, .Vav, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef, .Mem, .Yod, .MemFinal]
  ]
theorem v1_261_pair : verseCount .Hebrew v1_261 = 47 ∧ verseTotal .Hebrew v1_261 = 2901 := ⟨rfl, rfl⟩

/-- Genesis 25:4 (Pym 45, 1454). -/
def v1_262 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Nun, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Ayin, .Yod, .Pe, .He],
    [.Vav, .Ayin, .Pe, .Resh],
    [.Vav, .Het, .Nun, .KafFinal],
    [.Vav, .Alef, .Bet, .Yod, .Dalet, .Ayin],
    [.Vav, .Alef, .Lamed, .Dalet, .Ayin, .He],
    [.Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Bet, .Nun, .Yod],
    [.Qof, .Tet, .Vav, .Resh, .He]
  ]
theorem v1_262_pair : verseCount .Hebrew v1_262 = 45 ∧ verseTotal .Hebrew v1_262 = 1454 := ⟨rfl, rfl⟩

/-- Genesis 25:5 (Pym 23, 1940). -/
def v1_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_263_pair : verseCount .Hebrew v1_263 = 23 ∧ verseTotal .Hebrew v1_263 = 1940 := ⟨rfl, rfl⟩

/-- Genesis 25:6 (Pym 70, 4564). -/
def v1_264 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Nun, .Yod],
    [.He, .Pe, .Yod, .Lamed, .Gimel, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Tav, .Nun, .Tav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Bet, .Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Het, .Yod],
    [.Qof, .Dalet, .Mem, .He],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v1_264_pair : verseCount .Hebrew v1_264 = 70 ∧ verseTotal .Hebrew v1_264 = 4564 := ⟨rfl, rfl⟩

/-- Genesis 25:7 (Pym 46, 3590). -/
def v1_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Yod, .Mem, .Yod],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Yod],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal]
  ]
theorem v1_265_pair : verseCount .Hebrew v1_265 = 46 ∧ verseTotal .Hebrew v1_265 = 3590 := ⟨rfl, rfl⟩

/-- Genesis 25:8 (Pym 41, 1989). -/
def v1_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Shin, .Yod, .Bet, .He],
    [.Tet, .Vav, .Bet, .He],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav]
  ]
theorem v1_266_pair : verseCount .Hebrew v1_266 = 41 ∧ verseTotal .Hebrew v1_266 = 1989 := ⟨rfl, rfl⟩

/-- Genesis 25:9 (Pym 66, 4920). -/
def v1_267 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Bet, .Resh, .Vav],
    [.Alef, .Tav, .Vav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Resh, .Tav],
    [.He, .Mem, .Kaf, .Pe, .Lamed, .He],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .He],
    [.Ayin, .Pe, .Resh, .NunFinal],
    [.Bet, .NunFinal],
    [.Tsadi, .Het, .Resh],
    [.He, .Het, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Alef]
  ]
theorem v1_267_pair : verseCount .Hebrew v1_267 = 66 ∧ verseTotal .Hebrew v1_267 = 4920 := ⟨rfl, rfl⟩

/-- Genesis 25:10 (Pym 42, 4242). -/
def v1_268 : VerseOf .Hebrew := [
    [.He, .Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Nun, .He],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Mem, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Tav],
    [.Shin, .Mem, .He],
    [.Qof, .Bet, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Shin, .Resh, .He],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_268_pair : verseCount .Hebrew v1_268 = 42 ∧ verseTotal .Hebrew v1_268 = 4242 := ⟨rfl, rfl⟩

/-- Genesis 25:11 (Pym 54, 3033). -/
def v1_269 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Ayin, .MemFinal],
    [.Bet, .Alef, .Resh],
    [.Lamed, .Het, .Yod],
    [.Resh, .Alef, .Yod]
  ]
theorem v1_269_pair : verseCount .Hebrew v1_269 = 54 ∧ verseTotal .Hebrew v1_269 = 3033 := ⟨rfl, rfl⟩

/-- Genesis 25:12 (Pym 50, 4701). -/
def v1_270 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Lamed, .Dalet, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Dalet, .He],
    [.He, .Gimel, .Resh],
    [.He, .Mem, .Tsadi, .Resh, .Yod, .Tav],
    [.Shin, .Pe, .Het, .Tav],
    [.Shin, .Resh, .He],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_270_pair : verseCount .Hebrew v1_270 = 50 ∧ verseTotal .Hebrew v1_270 = 4701 := ⟨rfl, rfl⟩

/-- Genesis 25:13 (Pym 57, 4870). -/
def v1_271 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .Shin, .Mem, .Tav, .MemFinal],
    [.Lamed, .Tav, .Vav, .Lamed, .Dalet, .Tav, .MemFinal],
    [.Bet, .Kaf, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Nun, .Bet, .Yod, .Tav],
    [.Vav, .Qof, .Dalet, .Resh],
    [.Vav, .Alef, .Dalet, .Bet, .Alef, .Lamed],
    [.Vav, .Mem, .Bet, .Shin, .MemFinal]
  ]
theorem v1_271_pair : verseCount .Hebrew v1_271 = 57 ∧ verseTotal .Hebrew v1_271 = 4870 := ⟨rfl, rfl⟩

/-- Genesis 25:14 (Pym 14, 864). -/
def v1_272 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Mem, .Ayin],
    [.Vav, .Dalet, .Vav, .Mem, .He],
    [.Vav, .Mem, .Shin, .Alef]
  ]
theorem v1_272_pair : verseCount .Hebrew v1_272 = 14 ∧ verseTotal .Hebrew v1_272 = 864 := ⟨rfl, rfl⟩

/-- Genesis 25:15 (Pym 21, 1293). -/
def v1_273 : VerseOf .Hebrew := [
    [.Het, .Dalet, .Dalet],
    [.Vav, .Tav, .Yod, .Mem, .Alef],
    [.Yod, .Tet, .Vav, .Resh],
    [.Nun, .Pe, .Yod, .Shin],
    [.Vav, .Qof, .Dalet, .Mem, .He]
  ]
theorem v1_273_pair : verseCount .Hebrew v1_273 = 21 ∧ verseTotal .Hebrew v1_273 = 1293 := ⟨rfl, rfl⟩

/-- Genesis 25:16 (Pym 53, 4320). -/
def v1_274 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Mem, .Tav, .MemFinal],
    [.Bet, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Tet, .Yod, .Resh, .Tav, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Nun, .Shin, .Yod, .Alef, .MemFinal],
    [.Lamed, .Alef, .Mem, .Tav, .MemFinal]
  ]
theorem v1_274_pair : verseCount .Hebrew v1_274 = 53 ∧ verseTotal .Hebrew v1_274 = 4320 := ⟨rfl, rfl⟩

/-- Genesis 25:17 (Pym 59, 4361). -/
def v1_275 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Nun, .Yod],
    [.Het, .Yod, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Vav, .Yod, .Mem, .Tav],
    [.Vav, .Yod, .Alef, .Samekh, .PeFinal],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Yod, .Vav]
  ]
theorem v1_275_pair : verseCount .Hebrew v1_275 = 59 ∧ verseTotal .Hebrew v1_275 = 4361 := ⟨rfl, rfl⟩

/-- Genesis 25:18 (Pym 53, 3207). -/
def v1_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Nun, .Vav],
    [.Mem, .Het, .Vav, .Yod, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Kaf, .He],
    [.Alef, .Shin, .Vav, .Resh, .He],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Nun, .Pe, .Lamed]
  ]
theorem v1_276_pair : verseCount .Hebrew v1_276 = 53 ∧ verseTotal .Hebrew v1_276 = 3207 := ⟨rfl, rfl⟩

/-- Genesis 25:19 (Pym 36, 2302). -/
def v1_277 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tav, .Vav, .Lamed, .Dalet, .Tav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.He, .Vav, .Lamed, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Yod, .Tsadi, .Het, .Qof]
  ]
theorem v1_277_pair : verseCount .Hebrew v1_277 = 36 ∧ verseTotal .Hebrew v1_277 = 2302 := ⟨rfl, rfl⟩

/-- Genesis 25:20 (Pym 67, 4830). -/
def v1_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Qof, .Het, .Tav, .Vav],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Bet, .Tav],
    [.Bet, .Tav, .Vav, .Alef, .Lamed],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.Mem, .Pe, .Dalet, .NunFinal],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Het, .Vav, .Tav],
    [.Lamed, .Bet, .NunFinal],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_278_pair : verseCount .Hebrew v1_278 = 67 ∧ verseTotal .Hebrew v1_278 = 4830 := ⟨rfl, rfl⟩

/-- Genesis 25:21 (Pym 54, 4555). -/
def v1_279 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Kaf, .Het],
    [.Alef, .Shin, .Tav, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Qof, .Resh, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Ayin, .Tav, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .He, .Resh],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_279_pair : verseCount .Hebrew v1_279 = 54 ∧ verseTotal .Hebrew v1_279 = 4555 := ⟨rfl, rfl⟩

/-- Genesis 25:22 (Pym 49, 3561). -/
def v1_280 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Resh, .Tsadi, .Tsadi, .Vav],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Kaf, .NunFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Tav, .Lamed, .KafFinal],
    [.Lamed, .Dalet, .Resh, .Shin],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_280_pair : verseCount .Hebrew v1_280 = 49 ∧ verseTotal .Hebrew v1_280 = 3561 := ⟨rfl, rfl⟩

/-- Genesis 25:23 (Pym 65, 2784). -/
def v1_281 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He],
    [.Shin, .Nun, .Yod],
    [.Gimel, .Yod, .Yod, .MemFinal],
    [.Bet, .Bet, .Tet, .Nun, .KafFinal],
    [.Vav, .Shin, .Nun, .Yod],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Yod, .KafFinal],
    [.Yod, .Pe, .Resh, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef, .MemFinal],
    [.Mem, .Lamed, .Alef, .MemFinal],
    [.Yod, .Alef, .Mem, .TsadiFinal],
    [.Vav, .Resh, .Bet],
    [.Yod, .Ayin, .Bet, .Dalet],
    [.Tsadi, .Ayin, .Yod, .Resh]
  ]
theorem v1_281_pair : verseCount .Hebrew v1_281 = 65 ∧ verseTotal .Hebrew v1_281 = 2784 := ⟨rfl, rfl⟩

/-- Genesis 25:24 (Pym 27, 1242). -/
def v1_282 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav],
    [.Yod, .Mem, .Yod, .He],
    [.Lamed, .Lamed, .Dalet, .Tav],
    [.Vav, .He, .Nun, .He],
    [.Tav, .Vav, .Mem, .MemFinal],
    [.Bet, .Bet, .Tet, .Nun, .He]
  ]
theorem v1_282_pair : verseCount .Hebrew v1_282 = 27 ∧ verseTotal .Hebrew v1_282 = 1242 := ⟨rfl, rfl⟩

/-- Genesis 25:25 (Pym 39, 3076). -/
def v1_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Kaf, .Lamed, .Vav],
    [.Kaf, .Alef, .Dalet, .Resh, .Tav],
    [.Shin, .Ayin, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .Vav],
    [.Shin, .Mem, .Vav],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_283_pair : verseCount .Hebrew v1_283 = 39 ∧ verseTotal .Hebrew v1_283 = 3076 := ⟨rfl, rfl⟩

/-- Genesis 25:26 (Pym 62, 4406). -/
def v1_284 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Yod, .Tsadi, .Alef],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Dalet, .Vav],
    [.Alef, .Het, .Zayin, .Tav],
    [.Bet, .Ayin, .Qof, .Bet],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Tsadi, .Het, .Qof],
    [.Bet, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Bet, .Lamed, .Dalet, .Tav],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v1_284_pair : verseCount .Hebrew v1_284 = 62 ∧ verseTotal .Hebrew v1_284 = 4406 := ⟨rfl, rfl⟩

/-- Genesis 25:27 (Pym 52, 3297). -/
def v1_285 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Dalet, .Ayin],
    [.Tsadi, .Yod, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Shin, .Dalet, .He],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Yod, .Shin],
    [.Tav, .MemFinal],
    [.Yod, .Shin, .Bet],
    [.Alef, .He, .Lamed, .Yod, .MemFinal]
  ]
theorem v1_285_pair : verseCount .Hebrew v1_285 = 52 ∧ verseTotal .Hebrew v1_285 = 3297 := ⟨rfl, rfl⟩

/-- Genesis 25:28 (Pym 38, 2545). -/
def v1_286 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .He, .Bet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Tsadi, .Yod, .Dalet],
    [.Bet, .Pe, .Yod, .Vav],
    [.Vav, .Resh, .Bet, .Qof, .He],
    [.Alef, .He, .Bet, .Tav],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet]
  ]
theorem v1_286_pair : verseCount .Hebrew v1_286 = 38 ∧ verseTotal .Hebrew v1_286 = 2545 := ⟨rfl, rfl⟩

/-- Genesis 25:29 (Pym 32, 1257). -/
def v1_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Zayin, .Yod, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Yod, .PeFinal]
  ]
theorem v1_287_pair : verseCount .Hebrew v1_287 = 32 ∧ verseTotal .Hebrew v1_287 = 1257 := ⟨rfl, rfl⟩

/-- Genesis 25:30 (Pym 59, 2427). -/
def v1_288 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Lamed, .Ayin, .Yod, .Tet, .Nun, .Yod],
    [.Nun, .Alef],
    [.Mem, .NunFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .PeFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Alef, .Dalet, .Vav, .MemFinal]
  ]
theorem v1_288_pair : verseCount .Hebrew v1_288 = 59 ∧ verseTotal .Hebrew v1_288 = 2427 := ⟨rfl, rfl⟩

/-- Genesis 25:31 (Pym 26, 1863). -/
def v1_289 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Kaf, .Resh, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Resh, .Tav, .KafFinal],
    [.Lamed, .Yod]
  ]
theorem v1_289_pair : verseCount .Hebrew v1_289 = 26 ∧ verseTotal .Hebrew v1_289 = 1863 := ⟨rfl, rfl⟩

/-- Genesis 25:32 (Pym 35, 1671). -/
def v1_290 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Lamed, .Yod],
    [.Bet, .Kaf, .Resh, .He]
  ]
theorem v1_290_pair : verseCount .Hebrew v1_290 = 35 ∧ verseTotal .Hebrew v1_290 = 1671 := ⟨rfl, rfl⟩

/-- Genesis 25:33 (Pym 44, 2878). -/
def v1_291 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Lamed, .Yod],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Mem, .Kaf, .Resh],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet]
  ]
theorem v1_291_pair : verseCount .Hebrew v1_291 = 44 ∧ verseTotal .Hebrew v1_291 = 2878 := ⟨rfl, rfl⟩

/-- Genesis 25:34 (Pym 56, 3712). -/
def v1_292 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .Zayin, .Yod, .Dalet],
    [.Ayin, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Shin, .Tav],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Bet, .Zayin],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Bet, .Kaf, .Resh, .He]
  ]
theorem v1_292_pair : verseCount .Hebrew v1_292 = 56 ∧ verseTotal .Hebrew v1_292 = 3712 := ⟨rfl, rfl⟩

/-- Genesis 26:1 (Pym 69, 4108). -/
def v1_293 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Resh, .Ayin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Lamed, .Bet, .Dalet],
    [.He, .Resh, .Ayin, .Bet],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Gimel, .Resh, .Resh, .He]
  ]
theorem v1_293_pair : verseCount .Hebrew v1_293 = 69 ∧ verseTotal .Hebrew v1_293 = 4108 := ⟨rfl, rfl⟩

/-- Genesis 26:2 (Pym 45, 3033). -/
def v1_294 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Dalet],
    [.Mem, .Tsadi, .Resh, .Yod, .Mem, .He],
    [.Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v1_294_pair : verseCount .Hebrew v1_294 = 45 ∧ verseTotal .Hebrew v1_294 = 3033 := ⟨rfl, rfl⟩

/-- Genesis 26:3 (Pym 82, 6356). -/
def v1_295 : VerseOf .Hebrew := [
    [.Gimel, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Tav],
    [.He, .Alef, .Lamed],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Shin, .Bet, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .KafFinal]
  ]
theorem v1_295_pair : verseCount .Hebrew v1_295 = 82 ∧ verseTotal .Hebrew v1_295 = 6356 := ⟨rfl, rfl⟩

/-- Genesis 26:4 (Pym 68, 5493). -/
def v1_296 : VerseOf .Hebrew := [
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Tav],
    [.He, .Alef, .Lamed],
    [.Vav, .He, .Tav, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_296_pair : verseCount .Hebrew v1_296 = 68 ∧ verseTotal .Hebrew v1_296 = 5493 := ⟨rfl, rfl⟩

/-- Genesis 26:5 (Pym 45, 5111). -/
def v1_297 : VerseOf .Hebrew := [
    [.Ayin, .Qof, .Bet],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Vav, .Yod, .Shin, .Mem, .Resh],
    [.Mem, .Shin, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod],
    [.Het, .Qof, .Vav, .Tav, .Yod],
    [.Vav, .Tav, .Vav, .Resh, .Tav, .Yod]
  ]
theorem v1_297_pair : verseCount .Hebrew v1_297 = 45 ∧ verseTotal .Hebrew v1_297 = 5111 := ⟨rfl, rfl⟩

/-- Genesis 26:6 (Pym 12, 931). -/
def v1_298 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Gimel, .Resh, .Resh]
  ]
theorem v1_298_pair : verseCount .Hebrew v1_298 = 12 ∧ verseTotal .Hebrew v1_298 = 931 := ⟨rfl, rfl⟩

/-- Genesis 26:7 (Pym 81, 5629). -/
def v1_299 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Alef, .Shin, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Het, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Tav, .Yod],
    [.Pe, .NunFinal],
    [.Yod, .He, .Resh, .Gimel, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Resh, .Bet, .Qof, .He],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet, .Tav],
    [.Mem, .Resh, .Alef, .He],
    [.He, .Yod, .Alef]
  ]
theorem v1_299_pair : verseCount .Hebrew v1_299 = 81 ∧ verseTotal .Hebrew v1_299 = 5629 := ⟨rfl, rfl⟩

/-- Genesis 26:8 (Pym 73, 4637). -/
def v1_300 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Kaf, .Vav],
    [.Lamed, .Vav],
    [.Shin, .MemFinal],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Qof, .PeFinal],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Mem, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Shin, .Tav, .Vav]
  ]
theorem v1_300_pair : verseCount .Hebrew v1_300 = 73 ∧ verseTotal .Hebrew v1_300 = 4637 := ⟨rfl, rfl⟩

/-- Genesis 26:9 (Pym 78, 4723). -/
def v1_301 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .KafFinal],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Het, .Tav, .Yod],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Pe, .NunFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v1_301_pair : verseCount .Hebrew v1_301 = 78 ∧ verseTotal .Hebrew v1_301 = 4723 := ⟨rfl, rfl⟩

/-- Genesis 26:10 (Pym 55, 4311). -/
def v1_302 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .He],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Mem, .Ayin, .Tet],
    [.Shin, .Kaf, .Bet],
    [.Alef, .Het, .Dalet],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Tav, .KafFinal],
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .MemFinal]
  ]
theorem v1_302_pair : verseCount .Hebrew v1_302 = 55 ∧ verseTotal .Hebrew v1_302 = 4311 := ⟨rfl, rfl⟩

/-- Genesis 26:11 (Pym 45, 3127). -/
def v1_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .Gimel, .Ayin],
    [.Bet, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Alef, .Shin, .Tav, .Vav],
    [.Mem, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .Tav]
  ]
theorem v1_303_pair : verseCount .Hebrew v1_303 = 45 ∧ verseTotal .Hebrew v1_303 = 3127 := ⟨rfl, rfl⟩

/-- Genesis 26:12 (Pym 49, 2273). -/
def v1_304 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Resh, .Ayin],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Alef, .He],
    [.Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_304_pair : verseCount .Hebrew v1_304 = 49 ∧ verseTotal .Hebrew v1_304 = 2273 := ⟨rfl, rfl⟩

/-- Genesis 26:13 (Pym 31, 725). -/
def v1_305 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet, .Lamed],
    [.He, .Alef, .Yod, .Shin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Gimel, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_305_pair : verseCount .Hebrew v1_305 = 31 ∧ verseTotal .Hebrew v1_305 = 725 := ⟨rfl, rfl⟩

/-- Genesis 26:14 (Pym 44, 2640). -/
def v1_306 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Vav],
    [.Mem, .Qof, .Nun, .He],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Mem, .Qof, .Nun, .He],
    [.Bet, .Qof, .Resh],
    [.Vav, .Ayin, .Bet, .Dalet, .He],
    [.Resh, .Bet, .He],
    [.Vav, .Yod, .Qof, .Nun, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal]
  ]
theorem v1_306_pair : verseCount .Hebrew v1_306 = 44 ∧ verseTotal .Hebrew v1_306 = 2640 := ⟨rfl, rfl⟩

/-- Genesis 26:15 (Pym 57, 3782). -/
def v1_307 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Alef, .Resh, .Tav],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Samekh, .Tav, .Mem, .Vav, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed, .Alef, .Vav, .MemFinal],
    [.Ayin, .Pe, .Resh]
  ]
theorem v1_307_pair : verseCount .Hebrew v1_307 = 57 ∧ verseTotal .Hebrew v1_307 = 3782 := ⟨rfl, rfl⟩

/-- Genesis 26:16 (Pym 37, 1666). -/
def v1_308 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .KafFinal],
    [.Mem, .Ayin, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Tsadi, .Mem, .Tav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Alef, .Dalet]
  ]
theorem v1_308_pair : verseCount .Hebrew v1_308 = 37 ∧ verseTotal .Hebrew v1_308 = 1666 := ⟨rfl, rfl⟩

/-- Genesis 26:17 (Pym 28, 1879). -/
def v1_309 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Bet, .Nun, .Het, .Lamed],
    [.Gimel, .Resh, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .MemFinal]
  ]
theorem v1_309_pair : verseCount .Hebrew v1_309 = 28 ∧ verseTotal .Hebrew v1_309 = 1879 := ⟨rfl, rfl⟩

/-- Genesis 26:18 (Pym 97, 8202). -/
def v1_310 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Het, .Pe, .Resh],
    [.Alef, .Tav],
    [.Bet, .Alef, .Resh, .Tav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .Resh, .Vav],
    [.Bet, .Yod, .Mem, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Samekh, .Tav, .Mem, .Vav, .MemFinal],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He, .NunFinal],
    [.Shin, .Mem, .Vav, .Tav],
    [.Kaf, .Shin, .Mem, .Tav],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef],
    [.Lamed, .He, .NunFinal],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_310_pair : verseCount .Hebrew v1_310 = 97 ∧ verseTotal .Hebrew v1_310 = 8202 := ⟨rfl, rfl⟩

/-- Genesis 26:19 (Pym 36, 1548). -/
def v1_311 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Nun, .Het, .Lamed],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .Resh],
    [.Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_311_pair : verseCount .Hebrew v1_311 = 36 ∧ verseTotal .Hebrew v1_311 = 1548 := ⟨rfl, rfl⟩

/-- Genesis 26:20 (Pym 57, 4329). -/
def v1_312 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Yod, .Bet, .Vav],
    [.Resh, .Ayin, .Yod],
    [.Gimel, .Resh, .Resh],
    [.Ayin, .MemFinal],
    [.Resh, .Ayin, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Nun, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Bet, .Alef, .Resh],
    [.Ayin, .Shin, .Qof],
    [.Kaf, .Yod],
    [.He, .Tav, .Ayin, .Shin, .Qof, .Vav],
    [.Ayin, .Mem, .Vav]
  ]
theorem v1_312_pair : verseCount .Hebrew v1_312 = 57 ∧ verseTotal .Hebrew v1_312 = 4329 := ⟨rfl, rfl⟩

/-- Genesis 26:21 (Pym 37, 2540). -/
def v1_313 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav],
    [.Bet, .Alef, .Resh],
    [.Alef, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Resh, .Yod, .Bet, .Vav],
    [.Gimel, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Shin, .Tet, .Nun, .He]
  ]
theorem v1_313_pair : verseCount .Hebrew v1_313 = 37 ∧ verseTotal .Hebrew v1_313 = 2540 := ⟨rfl, rfl⟩

/-- Genesis 26:22 (Pym 75, 5464). -/
def v1_314 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Tav, .Qof],
    [.Mem, .Shin, .MemFinal],
    [.Vav, .Yod, .Het, .Pe, .Resh],
    [.Bet, .Alef, .Resh],
    [.Alef, .Het, .Resh, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Resh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .He],
    [.Resh, .Het, .Bet, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Resh, .Het, .Yod, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Pe, .Resh, .Yod, .Nun, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v1_314_pair : verseCount .Hebrew v1_314 = 75 ∧ verseTotal .Hebrew v1_314 = 5464 := ⟨rfl, rfl⟩

/-- Genesis 26:23 (Pym 13, 1071). -/
def v1_315 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin]
  ]
theorem v1_315_pair : verseCount .Hebrew v1_315 = 13 ∧ verseTotal .Hebrew v1_315 = 1071 := ⟨rfl, rfl⟩

/-- Genesis 26:24 (Pym 92, 4826). -/
def v1_316 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Vav, .Bet, .Resh, .Kaf, .Tav, .Yod, .KafFinal],
    [.Vav, .He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod]
  ]
theorem v1_316_pair : verseCount .Hebrew v1_316 = 92 ∧ verseTotal .Hebrew v1_316 = 4826 := ⟨rfl, rfl⟩

/-- Genesis 26:25 (Pym 49, 2636). -/
def v1_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .NunFinal],
    [.Shin, .MemFinal],
    [.Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Tet],
    [.Shin, .MemFinal],
    [.Alef, .He, .Lamed, .Vav],
    [.Vav, .Yod, .Kaf, .Resh, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Bet, .Alef, .Resh]
  ]
theorem v1_317_pair : verseCount .Hebrew v1_317 = 49 ∧ verseTotal .Hebrew v1_317 = 2636 := ⟨rfl, rfl⟩

/-- Genesis 26:26 (Pym 39, 2142). -/
def v1_318 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Yod, .Mem, .Lamed, .KafFinal],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Gimel, .Resh, .Resh],
    [.Vav, .Alef, .Het, .Zayin, .Tav],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Pe, .Yod, .Kaf, .Lamed],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef, .Vav]
  ]
theorem v1_318_pair : verseCount .Hebrew v1_318 = 39 ∧ verseTotal .Hebrew v1_318 = 2142 := ⟨rfl, rfl⟩

/-- Genesis 26:27 (Pym 49, 4105). -/
def v1_319 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Bet, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Shin, .Nun, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .Vav, .Nun, .Yod],
    [.Mem, .Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v1_319_pair : verseCount .Hebrew v1_319 = 49 ∧ verseTotal .Hebrew v1_319 = 4105 := ⟨rfl, rfl⟩

/-- Genesis 26:28 (Pym 71, 3915). -/
def v1_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Resh, .Alef, .Vav],
    [.Resh, .Alef, .Yod, .Nun, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Tav, .He, .Yod],
    [.Nun, .Alef],
    [.Alef, .Lamed, .He],
    [.Bet, .Yod, .Nun, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .Nun, .KafFinal],
    [.Vav, .Nun, .Kaf, .Resh, .Tav, .He],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v1_320_pair : verseCount .Hebrew v1_320 = 71 ∧ verseTotal .Hebrew v1_320 = 3915 := ⟨rfl, rfl⟩

/-- Genesis 26:29 (Pym 68, 5345). -/
def v1_321 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tav, .Ayin, .Shin, .He],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Resh, .Ayin, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Gimel, .Ayin, .Nun, .Vav, .KafFinal],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Resh, .Qof],
    [.Tet, .Vav, .Bet],
    [.Vav, .Nun, .Shin, .Lamed, .Het, .KafFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Tav, .He],
    [.Ayin, .Tav, .He],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_321_pair : verseCount .Hebrew v1_321 = 68 ∧ verseTotal .Hebrew v1_321 = 5345 := ⟨rfl, rfl⟩

/-- Genesis 26:30 (Pym 22, 2001). -/
def v1_322 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .Tav, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Tav, .Vav]
  ]
theorem v1_322_pair : verseCount .Hebrew v1_322 = 22 ∧ verseTotal .Hebrew v1_322 = 2001 := ⟨rfl, rfl⟩

/-- Genesis 26:31 (Pym 49, 2955). -/
def v1_323 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Mem, .Alef, .Tav, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v1_323_pair : verseCount .Hebrew v1_323 = 49 ∧ verseTotal .Hebrew v1_323 = 2955 := ⟨rfl, rfl⟩

/-- Genesis 26:32 (Pym 65, 2580). -/
def v1_324 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Gimel, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav],
    [.He, .Bet, .Alef, .Resh],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .Resh, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Mem, .Tsadi, .Alef, .Nun, .Vav],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v1_324_pair : verseCount .Hebrew v1_324 = 65 ∧ verseTotal .Hebrew v1_324 = 2580 := ⟨rfl, rfl⟩

/-- Genesis 26:33 (Pym 37, 2622). -/
def v1_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .He],
    [.Shin, .Bet, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v1_325_pair : verseCount .Hebrew v1_325 = 37 ∧ verseTotal .Hebrew v1_325 = 2622 := ⟨rfl, rfl⟩

/-- Genesis 26:34 (Pym 60, 5506). -/
def v1_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .Yod, .Tav],
    [.Bet, .Tav],
    [.Bet, .Alef, .Resh, .Yod],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Bet, .Shin, .Mem, .Tav],
    [.Bet, .Tav],
    [.Alef, .Yod, .Lamed, .NunFinal],
    [.He, .Het, .Tav, .Yod]
  ]
theorem v1_326_pair : verseCount .Hebrew v1_326 = 60 ∧ verseTotal .Hebrew v1_326 = 5506 := ⟨rfl, rfl⟩

/-- Genesis 26:35 (Pym 23, 1916). -/
def v1_327 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod, .Yod, .NunFinal],
    [.Mem, .Resh, .Tav],
    [.Resh, .Vav, .Het],
    [.Lamed, .Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Lamed, .Resh, .Bet, .Qof, .He]
  ]
theorem v1_327_pair : verseCount .Hebrew v1_327 = 23 ∧ verseTotal .Hebrew v1_327 = 1916 := ⟨rfl, rfl⟩

/-- Genesis 27:1 (Pym 70, 3683). -/
def v1_328 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Tav, .Kaf, .He, .Yod, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Mem, .Resh, .Alef, .Tav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Vav],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .Nun, .Yod]
  ]
theorem v1_328_pair : verseCount .Hebrew v1_328 = 70 ∧ verseTotal .Hebrew v1_328 = 3683 := ⟨rfl, rfl⟩

/-- Genesis 27:2 (Pym 29, 1972). -/
def v1_329 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Zayin, .Qof, .Nun, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Mem, .Vav, .Tav, .Yod]
  ]
theorem v1_329_pair : verseCount .Hebrew v1_329 = 29 ∧ verseTotal .Hebrew v1_329 = 1972 := ⟨rfl, rfl⟩

/-- Genesis 27:3 (Pym 39, 2870). -/
def v1_330 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Alef],
    [.Nun, .Alef],
    [.Kaf, .Lamed, .Yod, .KafFinal],
    [.Tav, .Lamed, .Yod, .KafFinal],
    [.Vav, .Qof, .Shin, .Tav, .KafFinal],
    [.Vav, .Tsadi, .Alef],
    [.He, .Shin, .Dalet, .He],
    [.Vav, .Tsadi, .Vav, .Dalet, .He],
    [.Lamed, .Yod],
    [.Tsadi, .Yod, .Dalet, .He]
  ]
theorem v1_330_pair : verseCount .Hebrew v1_330 = 39 ∧ verseTotal .Hebrew v1_330 = 2870 := ⟨rfl, rfl⟩

/-- Genesis 27:4 (Pym 56, 3760). -/
def v1_331 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .He, .Bet, .Tav, .Yod],
    [.Vav, .He, .Bet, .Yod, .Alef, .He],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav]
  ]
theorem v1_331_pair : verseCount .Hebrew v1_331 = 56 ∧ verseTotal .Hebrew v1_331 = 3760 := ⟨rfl, rfl⟩

/-- Genesis 27:5 (Pym 48, 3042). -/
def v1_332 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Qof, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Ayin, .Shin, .Vav],
    [.He, .Shin, .Dalet, .He],
    [.Lamed, .Tsadi, .Vav, .Dalet],
    [.Tsadi, .Yod, .Dalet],
    [.Lamed, .He, .Bet, .Yod, .Alef]
  ]
theorem v1_332_pair : verseCount .Hebrew v1_332 = 48 ∧ verseTotal .Hebrew v1_332 = 3042 := ⟨rfl, rfl⟩

/-- Genesis 27:6 (Pym 53, 3377). -/
def v1_333 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Qof, .He],
    [.Alef, .Mem, .Resh, .He],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Nun, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v1_333_pair : verseCount .Hebrew v1_333 = 53 ∧ verseTotal .Hebrew v1_333 = 3377 := ⟨rfl, rfl⟩

/-- Genesis 27:7 (Pym 50, 1935). -/
def v1_334 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Alef, .He],
    [.Lamed, .Yod],
    [.Tsadi, .Yod, .Dalet],
    [.Vav, .Ayin, .Shin, .He],
    [.Lamed, .Yod],
    [.Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .Kaf, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Vav, .Tav, .Yod]
  ]
theorem v1_334_pair : verseCount .Hebrew v1_334 = 50 ∧ verseTotal .Hebrew v1_334 = 1935 := ⟨rfl, rfl⟩

/-- Genesis 27:8 (Pym 28, 2249). -/
def v1_335 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Alef, .Tav, .KafFinal]
  ]
theorem v1_335_pair : verseCount .Hebrew v1_335 = 28 ∧ verseTotal .Hebrew v1_335 = 2249 := ⟨rfl, rfl⟩

/-- Genesis 27:9 (Pym 59, 3011). -/
def v1_336 : VerseOf .Hebrew := [
    [.Lamed, .KafFinal],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Qof, .Het],
    [.Lamed, .Yod],
    [.Mem, .Shin, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Gimel, .Dalet, .Yod, .Yod],
    [.Ayin, .Zayin, .Yod, .MemFinal],
    [.Tet, .Bet, .Yod, .MemFinal],
    [.Vav, .Alef, .Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .He, .Bet]
  ]
theorem v1_336_pair : verseCount .Hebrew v1_336 = 59 ∧ verseTotal .Hebrew v1_336 = 3011 := ⟨rfl, rfl⟩

/-- Genesis 27:10 (Pym 34, 2183). -/
def v1_337 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Alef, .Tav],
    [.Lamed, .Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Bet, .Ayin, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Vav, .Tav, .Vav]
  ]
theorem v1_337_pair : verseCount .Hebrew v1_337 = 34 ∧ verseTotal .Hebrew v1_337 = 2183 := ⟨rfl, rfl⟩

/-- Genesis 27:11 (Pym 43, 2691). -/
def v1_338 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Mem, .Vav],
    [.He, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod],
    [.Alef, .Yod, .Shin],
    [.Shin, .Ayin, .Resh],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Yod, .Shin],
    [.Het, .Lamed, .Qof]
  ]
theorem v1_338_pair : verseCount .Hebrew v1_338 = 43 ∧ verseTotal .Hebrew v1_338 = 2691 := ⟨rfl, rfl⟩

/-- Genesis 27:12 (Pym 50, 3022). -/
def v1_339 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Mem, .Shin, .Nun, .Yod],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Kaf, .Mem, .Tav, .Ayin, .Tav, .Ayin],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Qof, .Lamed, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Resh, .Kaf, .He]
  ]
theorem v1_339_pair : verseCount .Hebrew v1_339 = 50 ∧ verseTotal .Hebrew v1_339 = 3022 := ⟨rfl, rfl⟩

/-- Genesis 27:13 (Pym 37, 2259). -/
def v1_340 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Qof, .Lamed, .Lamed, .Tav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Vav, .Lamed, .KafFinal],
    [.Qof, .Het],
    [.Lamed, .Yod]
  ]
theorem v1_340_pair : verseCount .Hebrew v1_340 = 37 ∧ verseTotal .Hebrew v1_340 = 2259 := ⟨rfl, rfl⟩

/-- Genesis 27:14 (Pym 40, 1866). -/
def v1_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Alef, .Mem, .Vav],
    [.Vav, .Tav, .Ayin, .Shin],
    [.Alef, .Mem, .Vav],
    [.Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .He, .Bet],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_341_pair : verseCount .Hebrew v1_341 = 40 ∧ verseTotal .Hebrew v1_341 = 1866 := ⟨rfl, rfl⟩

/-- Genesis 27:15 (Pym 57, 5036). -/
def v1_342 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .He],
    [.He, .Gimel, .Dalet, .Lamed],
    [.He, .Het, .Mem, .Dalet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Vav, .Tav, .Lamed, .Bet, .Shin],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Nun, .He],
    [.He, .Qof, .Tet, .NunFinal]
  ]
theorem v1_342_pair : verseCount .Hebrew v1_342 = 57 ∧ verseTotal .Hebrew v1_342 = 5036 := ⟨rfl, rfl⟩

/-- Genesis 27:16 (Pym 40, 2675). -/
def v1_343 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Tav],
    [.Gimel, .Dalet, .Yod, .Yod],
    [.He, .Ayin, .Zayin, .Yod, .MemFinal],
    [.He, .Lamed, .Bet, .Yod, .Shin, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Het, .Lamed, .Qof, .Tav],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .Vav]
  ]
theorem v1_343_pair : verseCount .Hebrew v1_343 = 40 ∧ verseTotal .Hebrew v1_343 = 2675 := ⟨rfl, rfl⟩

/-- Genesis 27:17 (Pym 37, 3492). -/
def v1_344 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Het, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Tav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Nun, .He]
  ]
theorem v1_344_pair : verseCount .Hebrew v1_344 = 37 ∧ verseTotal .Hebrew v1_344 = 3492 := ⟨rfl, rfl⟩

/-- Genesis 27:18 (Pym 35, 1229). -/
def v1_345 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Bet, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_345_pair : verseCount .Hebrew v1_345 = 35 ∧ verseTotal .Hebrew v1_345 = 1229 := ⟨rfl, rfl⟩

/-- Genesis 27:19 (Pym 75, 5278). -/
def v1_346 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Kaf, .Resh, .KafFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Nun, .Alef],
    [.Shin, .Bet, .He],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Mem, .Tsadi, .Yod, .Dalet, .Yod],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_346_pair : verseCount .Hebrew v1_346 = 75 ∧ verseTotal .Hebrew v1_346 = 5278 := ⟨rfl, rfl⟩

/-- Genesis 27:20 (Pym 53, 2338). -/
def v1_347 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Vav],
    [.Mem, .He],
    [.Zayin, .He],
    [.Mem, .He, .Resh, .Tav],
    [.Lamed, .Mem, .Tsadi, .Alef],
    [.Bet, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Yod],
    [.He, .Qof, .Resh, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v1_347_pair : verseCount .Hebrew v1_347 = 53 ∧ verseTotal .Hebrew v1_347 = 2338 := ⟨rfl, rfl⟩

/-- Genesis 27:21 (Pym 44, 2399). -/
def v1_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Gimel, .Shin, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Mem, .Shin, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Tav, .He],
    [.Zayin, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef]
  ]
theorem v1_348_pair : verseCount .Hebrew v1_348 = 44 ∧ verseTotal .Hebrew v1_348 = 2399 := ⟨rfl, rfl⟩

/-- Genesis 27:22 (Pym 51, 2311). -/
def v1_349 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Mem, .Shin, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Qof, .Lamed],
    [.Qof, .Vav, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .He, .Yod, .Dalet, .Yod, .MemFinal],
    [.Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_349_pair : verseCount .Hebrew v1_349 = 51 ∧ verseTotal .Hebrew v1_349 = 2311 := ⟨rfl, rfl⟩

/-- Genesis 27:23 (Pym 39, 2023). -/
def v1_350 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Kaf, .Yod, .Resh, .Vav],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Kaf, .Yod, .Dalet, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Shin, .Ayin, .Resh, .Tav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav]
  ]
theorem v1_350_pair : verseCount .Hebrew v1_350 = 39 ∧ verseTotal .Hebrew v1_350 = 2023 := ⟨rfl, rfl⟩

/-- Genesis 27:24 (Pym 24, 1431). -/
def v1_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .He],
    [.Zayin, .He],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod]
  ]
theorem v1_351_pair : verseCount .Hebrew v1_351 = 24 ∧ verseTotal .Hebrew v1_351 = 1431 := ⟨rfl, rfl⟩

/-- Genesis 27:25 (Pym 60, 3413). -/
def v1_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Shin, .He],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Mem, .Tsadi, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Bet, .Resh, .Kaf, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod],
    [.Vav, .Yod, .Gimel, .Shin],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Yod, .Shin, .Tav]
  ]
theorem v1_352_pair : verseCount .Hebrew v1_352 = 60 ∧ verseTotal .Hebrew v1_352 = 3413 := ⟨rfl, rfl⟩

/-- Genesis 27:26 (Pym 31, 1403). -/
def v1_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Gimel, .Shin, .He],
    [.Nun, .Alef],
    [.Vav, .Shin, .Qof, .He],
    [.Lamed, .Yod],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_353_pair : verseCount .Hebrew v1_353 = 31 ∧ verseTotal .Hebrew v1_353 = 1403 := ⟨rfl, rfl⟩

/-- Genesis 27:27 (Pym 63, 3933). -/
def v1_354 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin],
    [.Vav, .Yod, .Shin, .Qof],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Resh, .Het],
    [.Alef, .Tav],
    [.Resh, .Yod, .Het],
    [.Bet, .Gimel, .Dalet, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .He],
    [.Resh, .Yod, .Het],
    [.Bet, .Nun, .Yod],
    [.Kaf, .Resh, .Yod, .Het],
    [.Shin, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v1_354_pair : verseCount .Hebrew v1_354 = 63 ∧ verseTotal .Hebrew v1_354 = 3933 := ⟨rfl, rfl⟩

/-- Genesis 27:28 (Pym 41, 3004). -/
def v1_355 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Mem, .Tet, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Mem, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Resh, .Bet],
    [.Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin]
  ]
theorem v1_355_pair : verseCount .Hebrew v1_355 = 41 ∧ verseTotal .Hebrew v1_355 = 3004 := ⟨rfl, rfl⟩

/-- Genesis 27:29 (Pym 70, 3746). -/
def v1_356 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Bet, .Dalet, .Vav, .KafFinal],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Yod, .MemFinal],
    [.He, .Vav, .He],
    [.Gimel, .Bet, .Yod, .Resh],
    [.Lamed, .Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav, .Vav],
    [.Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Alef, .Mem, .KafFinal],
    [.Alef, .Resh, .Resh, .Yod, .KafFinal],
    [.Alef, .Resh, .Vav, .Resh],
    [.Vav, .Mem, .Bet, .Resh, .Kaf, .Yod, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal]
  ]
theorem v1_356_pair : verseCount .Hebrew v1_356 = 70 ∧ verseTotal .Hebrew v1_356 = 3746 := ⟨rfl, rfl⟩

/-- Genesis 27:30 (Pym 70, 3454). -/
def v1_357 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Kaf, .Lamed, .He],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .KafFinal],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .Vav],
    [.Bet, .Alef],
    [.Mem, .Tsadi, .Yod, .Dalet, .Vav]
  ]
theorem v1_357_pair : verseCount .Hebrew v1_357 = 70 ∧ verseTotal .Hebrew v1_357 = 3454 := ⟨rfl, rfl⟩

/-- Genesis 27:31 (Pym 67, 2868). -/
def v1_358 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Tet, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Yod, .Qof, .MemFinal],
    [.Alef, .Bet, .Yod],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed],
    [.Mem, .Tsadi, .Yod, .Dalet],
    [.Bet, .Nun, .Vav],
    [.Bet, .Ayin, .Bet, .Vav, .Resh],
    [.Tav, .Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v1_358_pair : verseCount .Hebrew v1_358 = 67 ∧ verseTotal .Hebrew v1_358 = 2868 := ⟨rfl, rfl⟩

/-- Genesis 27:32 (Pym 38, 1984). -/
def v1_359 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Mem, .Yod],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Bet, .Nun, .KafFinal],
    [.Bet, .Kaf, .Resh, .KafFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v1_359_pair : verseCount .Hebrew v1_359 = 38 ∧ verseTotal .Hebrew v1_359 = 1984 := ⟨rfl, rfl⟩

/-- Genesis 27:33 (Pym 80, 2831). -/
def v1_360 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .Dalet],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Het, .Resh, .Dalet, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Yod],
    [.Alef, .Pe, .Vav, .Alef],
    [.He, .Vav, .Alef],
    [.He, .Tsadi, .Dalet],
    [.Tsadi, .Yod, .Dalet],
    [.Vav, .Yod, .Bet, .Alef],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Kaf, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Vav, .Alef, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Gimel, .MemFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Yod, .He, .Yod, .He]
  ]
theorem v1_360_pair : verseCount .Hebrew v1_360 = 80 ∧ verseTotal .Hebrew v1_360 = 2831 := ⟨rfl, rfl⟩

/-- Genesis 27:34 (Pym 62, 3100). -/
def v1_361 : VerseOf .Hebrew := [
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Tsadi, .Ayin, .Qof],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Vav, .Mem, .Resh, .He],
    [.Ayin, .Dalet],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef, .Bet, .Yod, .Vav],
    [.Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Bet, .Yod]
  ]
theorem v1_361_pair : verseCount .Hebrew v1_361 = 62 ∧ verseTotal .Hebrew v1_361 = 3100 := ⟨rfl, rfl⟩

/-- Genesis 27:35 (Pym 25, 1352). -/
def v1_362 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Bet, .Mem, .Resh, .Mem, .He],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Resh, .Kaf, .Tav, .KafFinal]
  ]
theorem v1_362_pair : verseCount .Hebrew v1_362 = 25 ∧ verseTotal .Hebrew v1_362 = 1352 := ⟨rfl, rfl⟩

/-- Genesis 27:36 (Pym 75, 5184). -/
def v1_363 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Yod],
    [.Qof, .Resh, .Alef],
    [.Shin, .Mem, .Vav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Ayin, .Qof, .Bet, .Nun, .Yod],
    [.Zayin, .He],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .Qof, .Het],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Tav, .He],
    [.Lamed, .Qof, .Het],
    [.Bet, .Resh, .Kaf, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Lamed, .Alef],
    [.Alef, .Tsadi, .Lamed, .Tav],
    [.Lamed, .Yod],
    [.Bet, .Resh, .Kaf, .He]
  ]
theorem v1_363_pair : verseCount .Hebrew v1_363 = 75 ∧ verseTotal .Hebrew v1_363 = 5184 := ⟨rfl, rfl⟩

/-- Genesis 27:37 (Pym 83, 5764). -/
def v1_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav],
    [.He, .NunFinal],
    [.Gimel, .Bet, .Yod, .Resh],
    [.Shin, .Mem, .Tav, .Yod, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Het, .Yod, .Vav],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Dalet, .Gimel, .NunFinal],
    [.Vav, .Tav, .Yod, .Resh, .Shin],
    [.Samekh, .Mem, .Kaf, .Tav, .Yod, .Vav],
    [.Vav, .Lamed, .Kaf, .He],
    [.Alef, .Pe, .Vav, .Alef],
    [.Mem, .He],
    [.Alef, .Ayin, .Shin, .He],
    [.Bet, .Nun, .Yod]
  ]
theorem v1_364_pair : verseCount .Hebrew v1_364 = 83 ∧ verseTotal .Hebrew v1_364 = 5764 := ⟨rfl, rfl⟩

/-- Genesis 27:38 (Pym 57, 2665). -/
def v1_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Alef, .Het, .Tav],
    [.He, .Vav, .Alef],
    [.Lamed, .KafFinal],
    [.Alef, .Bet, .Yod],
    [.Bet, .Resh, .Kaf, .Nun, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Bet, .Yod],
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Qof, .Lamed, .Vav],
    [.Vav, .Yod, .Bet, .KafFinal]
  ]
theorem v1_365_pair : verseCount .Hebrew v1_365 = 57 ∧ verseTotal .Hebrew v1_365 = 2665 := ⟨rfl, rfl⟩

/-- Genesis 27:39 (Pym 54, 2481). -/
def v1_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Mem, .Shin, .Mem, .Nun, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Yod, .He],
    [.Mem, .Vav, .Shin, .Bet, .KafFinal],
    [.Vav, .Mem, .Tet, .Lamed],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed]
  ]
theorem v1_366_pair : verseCount .Hebrew v1_366 = 54 ∧ verseTotal .Hebrew v1_366 = 2481 := ⟨rfl, rfl⟩

/-- Genesis 27:40 (Pym 50, 4191). -/
def v1_367 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Het, .Resh, .Bet, .KafFinal],
    [.Tav, .Het, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Tav, .Ayin, .Bet, .Dalet],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Resh, .Yod, .Dalet],
    [.Vav, .Pe, .Resh, .Qof, .Tav],
    [.Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .KafFinal]
  ]
theorem v1_367_pair : verseCount .Hebrew v1_367 = 50 ∧ verseTotal .Hebrew v1_367 = 4191 := ⟨rfl, rfl⟩

/-- Genesis 27:41 (Pym 73, 4323). -/
def v1_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Tet, .MemFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Ayin, .Lamed],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Lamed, .Bet, .Vav],
    [.Yod, .Qof, .Resh, .Bet, .Vav],
    [.Yod, .Mem, .Yod],
    [.Alef, .Bet, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .He, .Resh, .Gimel, .He],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Het, .Yod]
  ]
theorem v1_368_pair : verseCount .Hebrew v1_368 = 73 ∧ verseTotal .Hebrew v1_368 = 4323 := ⟨rfl, rfl⟩

/-- Genesis 27:42 (Pym 78, 5351). -/
def v1_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Resh, .Bet, .Qof, .He],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .He],
    [.He, .Gimel, .Dalet, .Lamed],
    [.Vav, .Tav, .Shin, .Lamed, .Het],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Lamed, .Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Nun, .He],
    [.He, .Qof, .Tet, .NunFinal],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Nun, .He],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Mem, .Tav, .Nun, .Het, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .He, .Resh, .Gimel, .KafFinal]
  ]
theorem v1_369_pair : verseCount .Hebrew v1_369 = 78 ∧ verseTotal .Hebrew v1_369 = 5351 := ⟨rfl, rfl⟩

/-- Genesis 27:43 (Pym 35, 1902). -/
def v1_370 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Bet, .Nun, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Lamed, .Yod],
    [.Vav, .Qof, .Vav, .MemFinal],
    [.Bet, .Resh, .Het],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Het, .Resh, .Nun, .He]
  ]
theorem v1_370_pair : verseCount .Hebrew v1_370 = 35 ∧ verseTotal .Hebrew v1_370 = 1902 := ⟨rfl, rfl⟩

/-- Genesis 27:44 (Pym 33, 2767). -/
def v1_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Vav, .Bet],
    [.Het, .Mem, .Tav],
    [.Alef, .Het, .Yod, .KafFinal]
  ]
theorem v1_371_pair : verseCount .Hebrew v1_371 = 33 ∧ verseTotal .Hebrew v1_371 = 2767 := ⟨rfl, rfl⟩

/-- Genesis 27:45 (Pym 65, 5320). -/
def v1_372 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet],
    [.Alef, .PeFinal],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Mem, .Mem, .KafFinal],
    [.Vav, .Shin, .Kaf, .Het],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Vav],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Alef, .Shin, .Kaf, .Lamed],
    [.Gimel, .MemFinal],
    [.Shin, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v1_372_pair : verseCount .Hebrew v1_372 = 65 ∧ verseTotal .Hebrew v1_372 = 5320 := ⟨rfl, rfl⟩

/-- Genesis 27:46 (Pym 74, 5475). -/
def v1_373 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .Lamed],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Qof, .Tsadi, .Tav, .Yod],
    [.Bet, .Het, .Yod, .Yod],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Het, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Qof, .Het],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Shin, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Het, .Tav],
    [.Kaf, .Alef, .Lamed, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Mem, .He],
    [.Lamed, .Yod],
    [.Het, .Yod, .Yod, .MemFinal]
  ]
theorem v1_373_pair : verseCount .Hebrew v1_373 = 74 ∧ verseTotal .Hebrew v1_373 = 5475 := ⟨rfl, rfl⟩

/-- Genesis 28:1 (Pym 53, 3332). -/
def v1_374 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_374_pair : verseCount .Hebrew v1_374 = 53 ∧ verseTotal .Hebrew v1_374 = 3332 := ⟨rfl, rfl⟩

/-- Genesis 28:2 (Pym 52, 3016). -/
def v1_375 : VerseOf .Hebrew := [
    [.Qof, .Vav, .MemFinal],
    [.Lamed, .KafFinal],
    [.Pe, .Dalet, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Bet, .Yod, .Tav, .He],
    [.Bet, .Tav, .Vav, .Alef, .Lamed],
    [.Alef, .Bet, .Yod],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Qof, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Lamed, .Bet, .NunFinal],
    [.Alef, .Het, .Yod],
    [.Alef, .Mem, .KafFinal]
  ]
theorem v1_375_pair : verseCount .Hebrew v1_375 = 52 ∧ verseTotal .Hebrew v1_375 = 3016 := ⟨rfl, rfl⟩

/-- Genesis 28:3 (Pym 36, 2314). -/
def v1_376 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Yod, .Pe, .Resh, .KafFinal],
    [.Vav, .Yod, .Resh, .Bet, .KafFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Lamed, .Qof, .He, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_376_pair : verseCount .Hebrew v1_376 = 36 ∧ verseTotal .Hebrew v1_376 = 2314 := ⟨rfl, rfl⟩

/-- Genesis 28:4 (Pym 60, 5871). -/
def v1_377 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal],
    [.Alef, .Tav, .KafFinal],
    [.Lamed, .Resh, .Shin, .Tav, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Gimel, .Resh, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .Alef, .Bet, .Resh, .He, .MemFinal]
  ]
theorem v1_377_pair : verseCount .Hebrew v1_377 = 60 ∧ verseTotal .Hebrew v1_377 = 5871 := ⟨rfl, rfl⟩

/-- Genesis 28:5 (Pym 60, 3382). -/
def v1_378 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Pe, .Dalet, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Alef, .Lamed],
    [.Lamed, .Bet, .NunFinal],
    [.Bet, .NunFinal],
    [.Bet, .Tav, .Vav, .Alef, .Lamed],
    [.He, .Alef, .Resh, .Mem, .Yod],
    [.Alef, .Het, .Yod],
    [.Resh, .Bet, .Qof, .He],
    [.Alef, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Ayin, .Shin, .Vav]
  ]
theorem v1_378_pair : verseCount .Hebrew v1_378 = 60 ∧ verseTotal .Hebrew v1_378 = 3382 := ⟨rfl, rfl⟩

/-- Genesis 28:6 (Pym 85, 6696). -/
def v1_379 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Resh, .KafFinal],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Tav],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Pe, .Dalet, .Nun, .He],
    [.Alef, .Resh, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Lamed, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Shin, .He],
    [.Bet, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Qof, .Het],
    [.Alef, .Shin, .He],
    [.Mem, .Bet, .Nun, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal]
  ]
theorem v1_379_pair : verseCount .Hebrew v1_379 = 85 ∧ verseTotal .Hebrew v1_379 = 6696 := ⟨rfl, rfl⟩

/-- Genesis 28:7 (Pym 32, 1188). -/
def v1_380 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Bet, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Mem, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Pe, .Dalet, .Nun, .He],
    [.Alef, .Resh, .MemFinal]
  ]
theorem v1_380_pair : verseCount .Hebrew v1_380 = 32 ∧ verseTotal .Hebrew v1_380 = 1188 := ⟨rfl, rfl⟩

/-- Genesis 28:8 (Pym 34, 2316). -/
def v1_381 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.Alef, .Bet, .Yod, .Vav]
  ]
theorem v1_381_pair : verseCount .Hebrew v1_381 = 34 ∧ verseTotal .Hebrew v1_381 = 2316 := ⟨rfl, rfl⟩

/-- Genesis 28:9 (Pym 61, 4801). -/
def v1_382 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Ayin, .Shin, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Mem, .Het, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Het, .Vav, .Tav],
    [.Nun, .Bet, .Yod, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Nun, .Shin, .Yod, .Vav],
    [.Lamed, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v1_382_pair : verseCount .Hebrew v1_382 = 61 ∧ verseTotal .Hebrew v1_382 = 4801 := ⟨rfl, rfl⟩

/-- Genesis 28:10 (Pym 23, 1233). -/
def v1_383 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Het, .Resh, .Nun, .He]
  ]
theorem v1_383_pair : verseCount .Hebrew v1_383 = 23 ∧ verseTotal .Hebrew v1_383 = 1233 := ⟨rfl, rfl⟩

/-- Genesis 28:11 (Pym 63, 3745). -/
def v1_384 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Gimel, .Ayin],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Alef, .Bet, .Nun, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Bet],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v1_384_pair : verseCount .Hebrew v1_384 = 63 ∧ verseTotal .Hebrew v1_384 = 3745 := ⟨rfl, rfl⟩

/-- Genesis 28:12 (Pym 60, 2435). -/
def v1_385 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Lamed, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.Samekh, .Lamed, .MemFinal],
    [.Mem, .Tsadi, .Bet],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Resh, .Alef, .Shin, .Vav],
    [.Mem, .Gimel, .Yod, .Ayin],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .He, .Nun, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v1_385_pair : verseCount .Hebrew v1_385 = 60 ∧ verseTotal .Hebrew v1_385 = 2435 := ⟨rfl, rfl⟩

/-- Genesis 28:13 (Pym 79, 3810). -/
def v1_386 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tsadi, .Bet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed, .He, .Yod],
    [.Yod, .Tsadi, .Het, .Qof],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Shin, .Kaf, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .Lamed, .Zayin, .Resh, .Ayin, .KafFinal]
  ]
theorem v1_386_pair : verseCount .Hebrew v1_386 = 79 ∧ verseTotal .Hebrew v1_386 = 3810 := ⟨rfl, rfl⟩

/-- Genesis 28:14 (Pym 65, 3816). -/
def v1_387 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Kaf, .Ayin, .Pe, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Pe, .Resh, .Tsadi, .Tav],
    [.Yod, .Mem, .He],
    [.Vav, .Qof, .Dalet, .Mem, .He],
    [.Vav, .Tsadi, .Pe, .Nun, .He],
    [.Vav, .Nun, .Gimel, .Bet, .He],
    [.Vav, .Nun, .Bet, .Resh, .Kaf, .Vav],
    [.Bet, .KafFinal],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin, .KafFinal]
  ]
theorem v1_387_pair : verseCount .Hebrew v1_387 = 65 ∧ verseTotal .Hebrew v1_387 = 3816 := ⟨rfl, rfl⟩

/-- Genesis 28:15 (Pym 78, 6633). -/
def v1_388 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .KafFinal],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Lamed, .KafFinal]
  ]
theorem v1_388_pair : verseCount .Hebrew v1_388 = 78 ∧ verseTotal .Hebrew v1_388 = 6633 := ⟨rfl, rfl⟩

/-- Genesis 28:16 (Pym 48, 2675). -/
def v1_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Qof, .TsadiFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Mem, .Shin, .Nun, .Tav, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Kaf, .NunFinal],
    [.Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod]
  ]
theorem v1_389_pair : verseCount .Hebrew v1_389 = 48 ∧ verseTotal .Hebrew v1_389 = 2675 := ⟨rfl, rfl⟩

/-- Genesis 28:17 (Pym 52, 2619). -/
def v1_390 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.Nun, .Vav, .Resh, .Alef],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Yod, .NunFinal],
    [.Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Zayin, .He],
    [.Shin, .Ayin, .Resh],
    [.He, .Shin, .Mem, .Yod, .MemFinal]
  ]
theorem v1_390_pair : verseCount .Hebrew v1_390 = 52 ∧ verseTotal .Hebrew v1_390 = 2619 := ⟨rfl, rfl⟩

/-- Genesis 28:18 (Pym 59, 5344). -/
def v1_391 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .MemFinal],
    [.Mem, .Resh, .Alef, .Shin, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav, .He],
    [.Mem, .Tsadi, .Bet, .He],
    [.Vav, .Yod, .Tsadi, .Qof],
    [.Shin, .Mem, .NunFinal],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .He]
  ]
theorem v1_391_pair : verseCount .Hebrew v1_391 = 59 ∧ verseTotal .Hebrew v1_391 = 5344 := ⟨rfl, rfl⟩

/-- Genesis 28:19 (Pym 43, 3046). -/
def v1_392 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Lamed, .Vav, .Zayin],
    [.Shin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v1_392_pair : verseCount .Hebrew v1_392 = 43 ∧ verseTotal .Hebrew v1_392 = 3046 := ⟨rfl, rfl⟩

/-- Genesis 28:20 (Pym 75, 3782). -/
def v1_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Resh],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Dalet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Nun, .Yod],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Bet, .Gimel, .Dalet],
    [.Lamed, .Lamed, .Bet, .Shin]
  ]
theorem v1_393_pair : verseCount .Hebrew v1_393 = 75 ∧ verseTotal .Hebrew v1_393 = 3782 := ⟨rfl, rfl⟩

/-- Genesis 28:21 (Pym 34, 1760). -/
def v1_394 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v1_394_pair : verseCount .Hebrew v1_394 = 34 ∧ verseTotal .Hebrew v1_394 = 1760 := ⟨rfl, rfl⟩

/-- Genesis 28:22 (Pym 54, 5087). -/
def v1_395 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Bet, .NunFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav, .Yod],
    [.Mem, .Tsadi, .Bet, .He],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tav, .NunFinal],
    [.Lamed, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Ayin, .Shin, .Resh, .Nun, .Vav],
    [.Lamed, .KafFinal]
  ]
theorem v1_395_pair : verseCount .Hebrew v1_395 = 54 ∧ verseTotal .Hebrew v1_395 = 5087 := ⟨rfl, rfl⟩

/-- Genesis 29:1 (Pym 27, 1316). -/
def v1_396 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Resh, .Gimel, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Resh, .Tsadi, .He],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v1_396_pair : verseCount .Hebrew v1_396 = 27 ∧ verseTotal .Hebrew v1_396 = 1316 := ⟨rfl, rfl⟩

/-- Genesis 29:2 (Pym 80, 4314). -/
def v1_397 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Bet, .Alef, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .He],
    [.Ayin, .Dalet, .Resh, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Resh, .Bet, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Kaf, .Yod],
    [.Mem, .NunFinal],
    [.He, .Bet, .Alef, .Resh],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Shin, .Qof, .Vav],
    [.He, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Bet, .NunFinal],
    [.Gimel, .Dalet, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Bet, .Alef, .Resh]
  ]
theorem v1_397_pair : verseCount .Hebrew v1_397 = 80 ∧ verseTotal .Hebrew v1_397 = 4314 := ⟨rfl, rfl⟩

/-- Genesis 29:3 (Pym 73, 4264). -/
def v1_398 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .Vav],
    [.Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .Gimel, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Bet, .Alef, .Resh],
    [.Vav, .He, .Shin, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Vav, .He, .Shin, .Yod, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Bet, .NunFinal],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Bet, .Alef, .Resh],
    [.Lamed, .Mem, .Qof, .Mem, .He]
  ]
theorem v1_398_pair : verseCount .Hebrew v1_398 = 73 ∧ verseTotal .Hebrew v1_398 = 4264 := ⟨rfl, rfl⟩

/-- Genesis 29:4 (Pym 37, 1751). -/
def v1_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Alef, .Het, .Yod],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Mem, .Het, .Resh, .NunFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav]
  ]
theorem v1_399_pair : verseCount .Hebrew v1_399 = 37 ∧ verseTotal .Hebrew v1_399 = 1751 := ⟨rfl, rfl⟩
