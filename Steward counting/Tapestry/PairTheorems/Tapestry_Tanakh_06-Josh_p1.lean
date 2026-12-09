/-!
# The Tapestry — Tanakh 06-Josh, part 1 of 2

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


/-- Joshua 1:1 (Pym 53, 3562). -/
def v0_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Mem, .Vav, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Mem, .Shin, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 53 ∧ verseTotal .Hebrew v0_0 = 3562 := ⟨rfl, rfl⟩

/-- Joshua 1:2 (Pym 69, 5168). -/
def v0_1 : VerseOf .Hebrew := [
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .Tav],
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Vav, .MemFinal],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 69 ∧ verseTotal .Hebrew v0_1 = 5168 := ⟨rfl, rfl⟩

/-- Joshua 1:3 (Pym 44, 4231). -/
def v0_2 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Resh, .KafFinal],
    [.Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Nun, .Tav, .Tav, .Yod, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 44 ∧ verseTotal .Hebrew v0_2 = 4231 := ⟨rfl, rfl⟩

/-- Joshua 1:4 (Pym 73, 3592). -/
def v0_3 : VerseOf .Hebrew := [
    [.Mem, .He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.He, .Zayin, .He],
    [.Vav, .Ayin, .Dalet],
    [.He, .Nun, .He, .Resh],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Het, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Yod, .He, .Yod, .He],
    [.Gimel, .Bet, .Vav, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 73 ∧ verseTotal .Hebrew v0_3 = 3592 := ⟨rfl, rfl⟩

/-- Joshua 1:5 (Pym 59, 3233). -/
def v0_4 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .Yod, .Tsadi, .Bet],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Pe, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Ayin, .Zayin, .Bet, .KafFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 59 ∧ verseTotal .Hebrew v0_4 = 3233 := ⟨rfl, rfl⟩

/-- Joshua 1:6 (Pym 52, 5133). -/
def v0_5 : VerseOf .Hebrew := [
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Tav, .Nun, .Het, .Yod, .Lamed],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 52 ∧ verseTotal .Hebrew v0_5 = 5133 := ⟨rfl, rfl⟩

/-- Joshua 1:7 (Pym 80, 6986). -/
def v0_6 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Tav, .Vav, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .KafFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Samekh, .Vav, .Resh],
    [.Mem, .Mem, .Nun, .Vav],
    [.Yod, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Alef, .Vav, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .Kaf, .Yod, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .KafFinal]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 80 ∧ verseTotal .Hebrew v0_6 = 6986 := ⟨rfl, rfl⟩

/-- Joshua 1:8 (Pym 83, 6561). -/
def v0_7 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Mem, .Vav, .Shin],
    [.Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Zayin, .He],
    [.Mem, .Pe, .Yod, .KafFinal],
    [.Vav, .He, .Gimel, .Yod, .Tav],
    [.Bet, .Vav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Shin, .Mem, .Resh],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Tav, .Tsadi, .Lamed, .Yod, .Het],
    [.Alef, .Tav],
    [.Dalet, .Resh, .Kaf, .KafFinal],
    [.Vav, .Alef, .Zayin],
    [.Tav, .Shin, .Kaf, .Yod, .Lamed]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 83 ∧ verseTotal .Hebrew v0_7 = 6561 := ⟨rfl, rfl⟩

/-- Joshua 1:9 (Pym 52, 3721). -/
def v0_8 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Kaf, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .KafFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 52 ∧ verseTotal .Hebrew v0_8 = 3721 := ⟨rfl, rfl⟩

/-- Joshua 1:10 (Pym 22, 1809). -/
def v0_9 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Shin, .Tet, .Resh, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 22 ∧ verseTotal .Hebrew v0_9 = 1809 := ⟨rfl, rfl⟩

/-- Joshua 1:11 (Pym 108, 8391). -/
def v0_10 : VerseOf .Hebrew := [
    [.Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Tsadi, .Vav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Kaf, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Tsadi, .Yod, .Dalet, .He],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Vav, .Dalet],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Resh, .Shin, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 108 ∧ verseTotal .Hebrew v0_10 = 8391 := ⟨rfl, rfl⟩

/-- Joshua 1:12 (Pym 38, 2116). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 38 ∧ verseTotal .Hebrew v0_11 = 2116 := ⟨rfl, rfl⟩

/-- Joshua 1:13 (Pym 68, 4662). -/
def v0_12 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Mem, .Nun, .Yod, .Het],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 68 ∧ verseTotal .Hebrew v0_12 = 4662 := ⟨rfl, rfl⟩

/-- Joshua 1:14 (Pym 89, 6691). -/
def v0_13 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Tet, .Pe, .Kaf, .MemFinal],
    [.Vav, .Mem, .Qof, .Nun, .Yod, .Kaf, .MemFinal],
    [.Yod, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Ayin, .Bet, .Resh, .Vav],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Ayin, .Zayin, .Resh, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 89 ∧ verseTotal .Hebrew v0_13 = 6691 := ⟨rfl, rfl⟩

/-- Joshua 1:15 (Pym 118, 9776). -/
def v0_14 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Nun, .Yod, .Het],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Het, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Shin, .Bet, .Tav, .MemFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Yod, .Resh, .Shin, .Tav, .Kaf, .MemFinal],
    [.Vav, .Yod, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 118 ∧ verseTotal .Hebrew v0_14 = 9776 := ⟨rfl, rfl⟩

/-- Joshua 1:16 (Pym 48, 4225). -/
def v0_15 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Nun, .Vav],
    [.Nun, .Ayin, .Shin, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Shin, .Lamed, .Het, .Nun, .Vav],
    [.Nun, .Lamed, .KafFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 48 ∧ verseTotal .Hebrew v0_15 = 4225 := ⟨rfl, rfl⟩

/-- Joshua 1:17 (Pym 56, 3552). -/
def v0_16 : VerseOf .Hebrew := [
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Resh, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Ayin, .Mem, .KafFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 56 ∧ verseTotal .Hebrew v0_16 = 3552 := ⟨rfl, rfl⟩

/-- Joshua 1:18 (Pym 55, 4863). -/
def v0_17 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Resh, .He],
    [.Alef, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tav, .Tsadi, .Vav, .Nun, .Vav],
    [.Yod, .Vav, .Mem, .Tav],
    [.Resh, .Qof],
    [.Het, .Zayin, .Qof],
    [.Vav, .Alef, .Mem, .TsadiFinal]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 55 ∧ verseTotal .Hebrew v0_17 = 4863 := ⟨rfl, rfl⟩

/-- Joshua 2:1 (Pym 100, 6994). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.He, .Shin, .Tet, .Yod, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Het, .Resh, .Shin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Kaf, .Vav],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Shin, .He],
    [.Zayin, .Vav, .Nun, .He],
    [.Vav, .Shin, .Mem, .He],
    [.Resh, .Het, .Bet],
    [.Vav, .Yod, .Shin, .Kaf, .Bet, .Vav],
    [.Shin, .Mem, .He]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 100 ∧ verseTotal .Hebrew v0_18 = 6994 := ⟨rfl, rfl⟩

/-- Joshua 2:2 (Pym 56, 3150). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.He, .Nun, .He],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Pe, .Resh],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 56 ∧ verseTotal .Hebrew v0_19 = 3150 := ⟨rfl, rfl⟩

/-- Joshua 2:3 (Pym 71, 3913). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Lamed],
    [.Resh, .Het, .Bet],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Lamed, .Bet, .Yod, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Het, .Pe, .Resh],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Vav]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 71 ∧ verseTotal .Hebrew v0_20 = 3913 := ⟨rfl, rfl⟩

/-- Joshua 2:4 (Pym 59, 4479). -/
def v0_21 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Het],
    [.He, .Alef, .Shin, .He],
    [.Alef, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tav, .Tsadi, .Pe, .Nun, .Vav],
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Kaf, .NunFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.He, .Mem, .He]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 59 ∧ verseTotal .Hebrew v0_21 = 4479 := ⟨rfl, rfl⟩

/-- Joshua 2:5 (Pym 69, 4390). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Shin, .Ayin, .Resh],
    [.Lamed, .Samekh, .Gimel, .Vav, .Resh],
    [.Bet, .Het, .Shin, .KafFinal],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Alef, .Nun, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Mem, .He, .Resh],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Gimel, .Vav, .MemFinal]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 69 ∧ verseTotal .Hebrew v0_22 = 4390 := ⟨rfl, rfl⟩

/-- Joshua 2:6 (Pym 40, 2932). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Alef],
    [.He, .Ayin, .Lamed, .Tav, .MemFinal],
    [.He, .Gimel, .Gimel, .He],
    [.Vav, .Tav, .Tet, .Mem, .Nun, .MemFinal],
    [.Bet, .Pe, .Shin, .Tav, .Yod],
    [.He, .Ayin, .TsadiFinal],
    [.He, .Ayin, .Resh, .Kaf, .Vav, .Tav],
    [.Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 40 ∧ verseTotal .Hebrew v0_23 = 2932 := ⟨rfl, rfl⟩

/-- Joshua 2:7 (Pym 67, 4582). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Ayin, .Lamed],
    [.He, .Mem, .Ayin, .Bet, .Resh, .Vav, .Tav],
    [.Vav, .He, .Shin, .Ayin, .Resh],
    [.Samekh, .Gimel, .Resh, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.He, .Resh, .Dalet, .Pe, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 67 ∧ verseTotal .Hebrew v0_24 = 4582 := ⟨rfl, rfl⟩

/-- Joshua 2:8 (Pym 31, 1486). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Shin, .Kaf, .Bet, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Gimel]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 31 ∧ verseTotal .Hebrew v0_25 = 1486 := ⟨rfl, rfl⟩

/-- Joshua 2:9 (Pym 77, 4842). -/
def v0_26 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Yod],
    [.Nun, .Pe, .Lamed, .He],
    [.Alef, .Yod, .Mem, .Tav, .Kaf, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Nun, .Mem, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 77 ∧ verseTotal .Hebrew v0_26 = 4842 := ⟨rfl, rfl⟩

/-- Joshua 2:10 (Pym 105, 8638). -/
def v0_27 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Samekh, .Yod, .Het, .NunFinal],
    [.Vav, .Lamed, .Ayin, .Vav, .Gimel],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Resh, .Mem, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 105 ∧ verseTotal .Hebrew v0_27 = 8638 := ⟨rfl, rfl⟩

/-- Joshua 2:11 (Pym 76, 3783). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Ayin],
    [.Vav, .Yod, .Mem, .Samekh],
    [.Lamed, .Bet, .Bet, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Mem, .He],
    [.Ayin, .Vav, .Dalet],
    [.Resh, .Vav, .Het],
    [.Bet, .Alef, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tav, .Het, .Tav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 76 ∧ verseTotal .Hebrew v0_28 = 3783 := ⟨rfl, rfl⟩

/-- Joshua 2:12 (Pym 67, 5746). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Shin, .Bet, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Nun, .Tav, .Tav, .MemFinal],
    [.Lamed, .Yod],
    [.Alef, .Vav, .Tav],
    [.Alef, .Mem, .Tav]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 67 ∧ verseTotal .Hebrew v0_29 = 5746 := ⟨rfl, rfl⟩

/-- Joshua 2:13 (Pym 61, 5986). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Bet, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Vav, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Mem, .Vav, .Tav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 61 ∧ verseTotal .Hebrew v0_30 = 5986 := ⟨rfl, rfl⟩

/-- Joshua 2:14 (Pym 83, 6442). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .He],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Pe, .Shin, .Nun, .Vav],
    [.Tav, .Het, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Gimel, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Zayin, .He],
    [.Vav, .He, .Yod, .He],
    [.Bet, .Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Ayin, .Mem, .KafFinal],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 83 ∧ verseTotal .Hebrew v0_31 = 6442 := ⟨rfl, rfl⟩

/-- Joshua 2:15 (Pym 47, 2497). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Vav, .Resh, .Dalet, .MemFinal],
    [.Bet, .Het, .Bet, .Lamed],
    [.Bet, .Ayin, .Dalet],
    [.He, .Het, .Lamed, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Tav, .He],
    [.Bet, .Qof, .Yod, .Resh],
    [.He, .Het, .Vav, .Mem, .He],
    [.Vav, .Bet, .Het, .Vav, .Mem, .He],
    [.He, .Yod, .Alef],
    [.Yod, .Vav, .Shin, .Bet, .Tav]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 47 ∧ verseTotal .Hebrew v0_32 = 2497 := ⟨rfl, rfl⟩

/-- Joshua 2:16 (Pym 73, 5380). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.He, .He, .Resh, .He],
    [.Lamed, .Kaf, .Vav],
    [.Pe, .NunFinal],
    [.Yod, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Resh, .Dalet, .Pe, .Yod, .MemFinal],
    [.Vav, .Nun, .Het, .Bet, .Tav, .MemFinal],
    [.Shin, .Mem, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet],
    [.He, .Resh, .Dalet, .Pe, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Lamed, .Dalet, .Resh, .Kaf, .Kaf, .MemFinal]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 73 ∧ verseTotal .Hebrew v0_33 = 5380 := ⟨rfl, rfl⟩

/-- Joshua 2:17 (Pym 44, 3213). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Qof, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Shin, .Bet, .Ayin, .Tav, .KafFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Bet, .Ayin, .Tav, .Nun, .Vav]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 44 ∧ verseTotal .Hebrew v0_34 = 3213 := ⟨rfl, rfl⟩

/-- Joshua 2:18 (Pym 100, 7809). -/
def v0_35 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Tav, .Qof, .Vav, .Tav],
    [.Het, .Vav, .Tet],
    [.He, .Shin, .Nun, .Yod],
    [.He, .Zayin, .He],
    [.Tav, .Qof, .Shin, .Resh, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Resh, .Dalet, .Tav, .Nun, .Vav],
    [.Bet, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .KafFinal],
    [.Tav, .Alef, .Samekh, .Pe, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Bet, .Yod, .Tav, .He]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 100 ∧ verseTotal .Hebrew v0_35 = 7809 := ⟨rfl, rfl⟩

/-- Joshua 2:19 (Pym 80, 5102). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Dalet, .Lamed, .Tav, .Yod],
    [.Bet, .Yod, .Tav, .KafFinal],
    [.He, .Het, .Vav, .Tsadi, .He],
    [.Dalet, .Mem, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Vav],
    [.Vav, .Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Qof, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .He, .Yod, .He],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Dalet, .Mem, .Vav],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .Vav],
    [.Alef, .MemFinal],
    [.Yod, .Dalet],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Vav]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 80 ∧ verseTotal .Hebrew v0_36 = 5102 := ⟨rfl, rfl⟩

/-- Joshua 2:20 (Pym 43, 3602). -/
def v0_37 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Tav, .Gimel, .Yod, .Dalet, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Nun, .Vav],
    [.Zayin, .He],
    [.Vav, .He, .Yod, .Yod, .Nun, .Vav],
    [.Nun, .Qof, .Yod, .MemFinal],
    [.Mem, .Shin, .Bet, .Ayin, .Tav, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Bet, .Ayin, .Tav, .Nun, .Vav]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 43 ∧ verseTotal .Hebrew v0_37 = 3602 := ⟨rfl, rfl⟩

/-- Joshua 2:21 (Pym 48, 4655). -/
def v0_38 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Tav, .Qof, .Shin, .Resh],
    [.Alef, .Tav],
    [.Tav, .Qof, .Vav, .Tav],
    [.He, .Shin, .Nun, .Yod],
    [.Bet, .Het, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 48 ∧ verseTotal .Hebrew v0_38 = 4655 := ⟨rfl, rfl⟩

/-- Joshua 2:22 (Pym 66, 4045). -/
def v0_39 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .He, .Resh, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .MemFinal],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Shin, .Bet, .Vav],
    [.He, .Resh, .Dalet, .Pe, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Qof, .Shin, .Vav],
    [.He, .Resh, .Dalet, .Pe, .Yod, .MemFinal],
    [.Bet, .Kaf, .Lamed],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Vav]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 66 ∧ verseTotal .Hebrew v0_39 = 4045 := ⟨rfl, rfl⟩

/-- Joshua 2:23 (Pym 68, 4303). -/
def v0_40 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Shin, .Nun, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Vav],
    [.Mem, .He, .He, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Tsadi, .Alef, .Vav, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 68 ∧ verseTotal .Hebrew v0_40 = 4303 := ⟨rfl, rfl⟩

/-- Joshua 2:24 (Pym 58, 3112). -/
def v0_41 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Nun, .Mem, .Gimel, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 58 ∧ verseTotal .Hebrew v0_41 = 3112 := ⟨rfl, rfl⟩

/-- Joshua 3:1 (Pym 66, 3645). -/
def v0_42 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Mem, .He, .Shin, .Tet, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Tet, .Resh, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 66 ∧ verseTotal .Hebrew v0_42 = 3645 := ⟨rfl, rfl⟩

/-- Joshua 3:2 (Pym 37, 2666). -/
def v0_43 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.He, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet],
    [.He, .Mem, .Het, .Nun, .He]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 37 ∧ verseTotal .Hebrew v0_43 = 2666 := ⟨rfl, rfl⟩

/-- Joshua 3:3 (Pym 87, 6024). -/
def v0_44 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Resh, .Alef, .Vav, .Tav, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Samekh, .Ayin, .Vav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Kaf, .MemFinal],
    [.Vav, .He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .Vav]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 87 ∧ verseTotal .Hebrew v0_44 = 6024 := ⟨rfl, rfl⟩

/-- Joshua 3:4 (Pym 94, 6591). -/
def v0_45 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Resh, .Het, .Vav, .Qof],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Yod, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Mem, .He],
    [.Bet, .Mem, .Dalet, .He],
    [.Alef, .Lamed],
    [.Tav, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Bet, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Mem, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 94 ∧ verseTotal .Hebrew v0_45 = 6591 := ⟨rfl, rfl⟩

/-- Joshua 3:5 (Pym 46, 3229). -/
def v0_46 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Mem, .Het, .Resh],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 46 ∧ verseTotal .Hebrew v0_46 = 3229 := ⟨rfl, rfl⟩

/-- Joshua 3:6 (Pym 76, 5186). -/
def v0_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 76 ∧ verseTotal .Hebrew v0_47 = 5186 := ⟨rfl, rfl⟩

/-- Joshua 3:7 (Pym 73, 3845). -/
def v0_48 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Het, .Lamed],
    [.Gimel, .Dalet, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Ayin, .MemFinal],
    [.Mem, .Shin, .He],
    [.Alef, .He, .Yod, .He],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 73 ∧ verseTotal .Hebrew v0_48 = 3845 := ⟨rfl, rfl⟩

/-- Joshua 3:8 (Pym 60, 4407). -/
def v0_49 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .Bet, .Alef, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal],
    [.Tav, .Ayin, .Mem, .Dalet, .Vav]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 60 ∧ verseTotal .Hebrew v0_49 = 4407 := ⟨rfl, rfl⟩

/-- Joshua 3:9 (Pym 47, 2822). -/
def v0_50 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Gimel, .Shin, .Vav],
    [.He, .Nun, .He],
    [.Vav, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 47 ∧ verseTotal .Hebrew v0_50 = 2822 := ⟨rfl, rfl⟩

/-- Joshua 3:10 (Pym 99, 7184). -/
def v0_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Zayin, .Alef, .Tav],
    [.Tav, .Dalet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Lamed],
    [.Het, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Vav, .He, .Vav, .Resh, .Shin],
    [.Yod, .Vav, .Resh, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Gimel, .Resh, .Gimel, .Shin, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 99 ∧ verseTotal .Hebrew v0_51 = 7184 := ⟨rfl, rfl⟩

/-- Joshua 3:11 (Pym 36, 2109). -/
def v0_52 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 36 ∧ verseTotal .Hebrew v0_52 = 2109 := ⟨rfl, rfl⟩

/-- Joshua 3:12 (Pym 45, 3817). -/
def v0_53 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Nun, .Yod],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Mem, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Shin, .Bet, .Tet]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 45 ∧ verseTotal .Hebrew v0_53 = 3817 := ⟨rfl, rfl⟩

/-- Joshua 3:13 (Pym 92, 4148). -/
def v0_54 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Nun, .Vav, .Het],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Kaf, .Resh, .Tav, .Vav, .NunFinal],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.Nun, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 92 ∧ verseTotal .Hebrew v0_54 = 4148 := ⟨rfl, rfl⟩

/-- Joshua 3:14 (Pym 57, 3092). -/
def v0_55 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Nun, .Samekh, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Alef, .He, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 57 ∧ verseTotal .Hebrew v0_55 = 3092 := ⟨rfl, rfl⟩

/-- Joshua 3:15 (Pym 82, 3827). -/
def v0_56 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Vav, .Alef],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Resh, .Gimel, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Nun, .Tet, .Bet, .Lamed, .Vav],
    [.Bet, .Qof, .Tsadi, .He],
    [.He, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Qof, .Tsadi, .Yod, .Resh]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 82 ∧ verseTotal .Hebrew v0_56 = 3827 := ⟨rfl, rfl⟩

/-- Joshua 3:16 (Pym 101, 5645). -/
def v0_57 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.He, .Mem, .Yod, .MemFinal],
    [.He, .Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Mem, .Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Qof, .Mem, .Vav],
    [.Nun, .Dalet],
    [.Alef, .Het, .Dalet],
    [.He, .Resh, .Het, .Qof],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Alef, .Dalet, .MemFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Dalet],
    [.Tsadi, .Resh, .Tav, .NunFinal],
    [.Vav, .He, .Yod, .Resh, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Tav, .Mem, .Vav],
    [.Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Vav, .He, .Ayin, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Nun, .Gimel, .Dalet],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 101 ∧ verseTotal .Hebrew v0_57 = 5645 := ⟨rfl, rfl⟩

/-- Joshua 3:17 (Pym 89, 5719). -/
def v0_58 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Mem, .Dalet, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Het, .Resh, .Bet, .He],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Kaf, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet, .He],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 89 ∧ verseTotal .Hebrew v0_58 = 5719 := ⟨rfl, rfl⟩

/-- Joshua 4:1 (Pym 49, 3026). -/
def v0_59 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.Lamed, .Ayin, .Bet, .Vav, .Resh],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 49 ∧ verseTotal .Hebrew v0_59 = 3026 := ⟨rfl, rfl⟩

/-- Joshua 4:2 (Pym 39, 2779). -/
def v0_60 : VerseOf .Hebrew := [
    [.Qof, .Het, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Shin, .Bet, .Tet]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 39 ∧ verseTotal .Hebrew v0_60 = 2779 := ⟨rfl, rfl⟩

/-- Joshua 4:3 (Pym 106, 7577). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Vav, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Alef, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Mem, .Tsadi, .Bet],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Bet, .Resh, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Vav, .He, .Nun, .Het, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Mem, .Lamed, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Vav],
    [.He, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 106 ∧ verseTotal .Hebrew v0_61 = 7577 := ⟨rfl, rfl⟩

/-- Joshua 4:4 (Pym 55, 4253). -/
def v0_62 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.He, .Ayin, .Shin, .Resh],
    [.Alef, .Yod, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .NunFinal],
    [.Mem, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Shin, .Bet, .Tet]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 55 ∧ verseTotal .Hebrew v0_62 = 4253 := ⟨rfl, rfl⟩

/-- Joshua 4:5 (Pym 86, 5216). -/
def v0_63 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Resh, .Yod, .Mem, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Bet, .NunFinal],
    [.Alef, .Het, .Tav],
    [.Ayin, .Lamed],
    [.Shin, .Kaf, .Mem, .Vav],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 86 ∧ verseTotal .Hebrew v0_63 = 5216 := ⟨rfl, rfl⟩

/-- Joshua 4:6 (Pym 55, 3141). -/
def v0_64 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .He, .Yod, .He],
    [.Zayin, .Alef, .Tav],
    [.Alef, .Vav, .Tav],
    [.Bet, .Qof, .Resh, .Bet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 55 ∧ verseTotal .Hebrew v0_64 = 3141 := ⟨rfl, rfl⟩

/-- Joshua 4:7 (Pym 99, 6266). -/
def v0_65 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Yod, .Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Yod, .Resh, .Dalet, .NunFinal],
    [.Nun, .Kaf, .Resh, .Tav, .Vav],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .He, .Yod, .Vav],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Lamed, .Zayin, .Kaf, .Resh, .Vav, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 99 ∧ verseTotal .Hebrew v0_65 = 6266 := ⟨rfl, rfl⟩

/-- Joshua 4:8 (Pym 113, 8139). -/
def v0_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Bet, .Tet, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Nun, .Het, .Vav, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 113 ∧ verseTotal .Hebrew v0_66 = 8139 := ⟨rfl, rfl⟩

/-- Joshua 4:9 (Pym 77, 5754). -/
def v0_67 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Mem, .Tsadi, .Bet],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Shin, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 77 ∧ verseTotal .Hebrew v0_67 = 5754 := ⟨rfl, rfl⟩

/-- Joshua 4:10 (Pym 100, 6682). -/
def v0_68 : VerseOf .Hebrew := [
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 100 ∧ verseTotal .Hebrew v0_68 = 6682 := ⟨rfl, rfl⟩

/-- Joshua 4:11 (Pym 47, 2457). -/
def v0_69 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 47 ∧ verseTotal .Hebrew v0_69 = 2457 := ⟨rfl, rfl⟩

/-- Joshua 4:12 (Pym 64, 3844). -/
def v0_70 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Shin, .He]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 64 ∧ verseTotal .Hebrew v0_70 = 3844 := ⟨rfl, rfl⟩

/-- Joshua 4:13 (Pym 49, 2266). -/
def v0_71 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Het, .Lamed, .Vav, .Tsadi, .Yod],
    [.He, .Tsadi, .Bet, .Alef],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 49 ∧ verseTotal .Hebrew v0_71 = 2266 := ⟨rfl, rfl⟩

/-- Joshua 4:14 (Pym 64, 3921). -/
def v0_72 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Gimel, .Dalet, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Resh, .Alef, .Vav],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Het, .Yod, .Yod, .Vav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 64 ∧ verseTotal .Hebrew v0_72 = 3921 := ⟨rfl, rfl⟩

/-- Joshua 4:15 (Pym 20, 976). -/
def v0_73 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 20 ∧ verseTotal .Hebrew v0_73 = 976 := ⟨rfl, rfl⟩

/-- Joshua 4:16 (Pym 36, 2216). -/
def v0_74 : VerseOf .Hebrew := [
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Ayin, .Dalet, .Vav, .Tav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 36 ∧ verseTotal .Hebrew v0_74 = 2216 := ⟨rfl, rfl⟩

/-- Joshua 4:17 (Pym 31, 1770). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 31 ∧ verseTotal .Hebrew v0_75 = 1770 := ⟨rfl, rfl⟩

/-- Joshua 4:18 (Pym 108, 7068). -/
def v0_76 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Nun, .Tav, .Qof, .Vav],
    [.Kaf, .Pe, .Vav, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Bet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Mem, .Qof, .Vav, .Mem, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Kaf, .Tav, .Mem, .Vav, .Lamed],
    [.Shin, .Lamed, .Shin, .Vav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Dalet, .Vav, .Tav, .Yod, .Vav]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 108 ∧ verseTotal .Hebrew v0_76 = 7068 := ⟨rfl, rfl⟩

/-- Joshua 4:19 (Pym 52, 2902). -/
def v0_77 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .MemFinal],
    [.Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .Ayin, .Shin, .Vav, .Resh],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Resh, .Alef, .Shin, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Bet, .Qof, .Tsadi, .He],
    [.Mem, .Zayin, .Resh, .Het],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 52 ∧ verseTotal .Hebrew v0_77 = 2902 := ⟨rfl, rfl⟩

/-- Joshua 4:20 (Pym 49, 3499). -/
def v0_78 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .He],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Qof, .Het, .Vav],
    [.Mem, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 49 ∧ verseTotal .Hebrew v0_78 = 3499 := ⟨rfl, rfl⟩

/-- Joshua 4:21 (Pym 59, 3745). -/
def v0_79 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Alef, .Lamed, .Vav, .NunFinal],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Het, .Resh],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .He],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 59 ∧ verseTotal .Hebrew v0_79 = 3745 := ⟨rfl, rfl⟩

/-- Joshua 4:22 (Pym 41, 3144). -/
def v0_80 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Dalet, .Ayin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Bet, .Shin, .He],
    [.Ayin, .Bet, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 41 ∧ verseTotal .Hebrew v0_80 = 3144 := ⟨rfl, rfl⟩

/-- Joshua 4:23 (Pym 84, 5038). -/
def v0_81 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Bet, .Resh, .Kaf, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Yod, .MemFinal],
    [.Samekh, .Vav, .PeFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Mem, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.Ayin, .Bet, .Resh, .Nun, .Vav]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 84 ∧ verseTotal .Hebrew v0_81 = 5038 := ⟨rfl, rfl⟩

/-- Joshua 4:24 (Pym 61, 3266). -/
def v0_82 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Dalet, .Ayin, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Mem, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Het, .Zayin, .Qof, .He],
    [.He, .Yod, .Alef],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Resh, .Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 61 ∧ verseTotal .Hebrew v0_82 = 3266 := ⟨rfl, rfl⟩

/-- Joshua 5:1 (Pym 131, 7505). -/
def v0_83 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Mem, .He],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Vav, .Bet, .Yod, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Yod],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.Ayin, .Bet, .Resh, .Nun, .Vav],
    [.Vav, .Yod, .Mem, .Samekh],
    [.Lamed, .Bet, .Bet, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Resh, .Vav, .Het],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 131 ∧ verseTotal .Hebrew v0_83 = 7505 := ⟨rfl, rfl⟩

/-- Joshua 5:2 (Pym 55, 4711). -/
def v0_84 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Vav, .Bet],
    [.Mem, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Nun, .Yod, .Tav]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 55 ∧ verseTotal .Hebrew v0_84 = 4711 := ⟨rfl, rfl⟩

/-- Joshua 5:3 (Pym 46, 4076). -/
def v0_85 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Ayin, .Tav],
    [.He, .Ayin, .Resh, .Lamed, .Vav, .Tav]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 46 ∧ verseTotal .Hebrew v0_85 = 4076 := ⟨rfl, rfl⟩

/-- Joshua 5:4 (Pym 73, 4576). -/
def v0_86 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Zayin, .Kaf, .Resh, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Tav, .Vav],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 73 ∧ verseTotal .Hebrew v0_86 = 4576 := ⟨rfl, rfl⟩

/-- Joshua 5:5 (Pym 57, 2296). -/
def v0_87 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Lamed, .Dalet, .Yod, .MemFinal],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Bet, .Dalet, .Resh, .KafFinal],
    [.Bet, .Tsadi, .Alef, .Tav, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .Vav]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 57 ∧ verseTotal .Hebrew v0_87 = 2296 := ⟨rfl, rfl⟩

/-- Joshua 5:6 (Pym 144, 10626). -/
def v0_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Yod, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Resh, .Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 144 ∧ verseTotal .Hebrew v0_88 = 10626 := ⟨rfl, rfl⟩

/-- Joshua 5:7 (Pym 51, 3630). -/
def v0_89 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Tav, .Het, .Tav, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Mem, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Yod],
    [.Ayin, .Resh, .Lamed, .Yod, .MemFinal],
    [.He, .Yod, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Mem, .Lamed, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Dalet, .Resh, .KafFinal]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 51 ∧ verseTotal .Hebrew v0_89 = 3630 := ⟨rfl, rfl⟩

/-- Joshua 5:8 (Pym 43, 2998). -/
def v0_90 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod],
    [.Lamed, .He, .Mem, .Vav, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Tav, .Het, .Tav, .MemFinal],
    [.Bet, .Mem, .Het, .Nun, .He],
    [.Ayin, .Dalet],
    [.Het, .Yod, .Vav, .Tav, .MemFinal]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 43 ∧ verseTotal .Hebrew v0_90 = 2998 := ⟨rfl, rfl⟩

/-- Joshua 5:9 (Pym 71, 3977). -/
def v0_91 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.He, .Yod, .Vav, .MemFinal],
    [.Gimel, .Lamed, .Vav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Resh, .Pe, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Gimel, .Lamed, .Gimel, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 71 ∧ verseTotal .Hebrew v0_91 = 3977 := ⟨rfl, rfl⟩

/-- Joshua 5:10 (Pym 60, 4133). -/
def v0_92 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Bet, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Ayin, .Shin, .Resh],
    [.Yod, .Vav, .MemFinal],
    [.Lamed, .Het, .Dalet, .Shin],
    [.Bet, .Ayin, .Resh, .Bet],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 60 ∧ verseTotal .Hebrew v0_92 = 4133 := ⟨rfl, rfl⟩

/-- Joshua 5:11 (Pym 44, 2496). -/
def v0_93 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.He, .Pe, .Samekh, .Het],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Vav, .Qof, .Lamed, .Vav, .Yod],
    [.Bet, .Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 44 ∧ verseTotal .Hebrew v0_93 = 2496 := ⟨rfl, rfl⟩

/-- Joshua 5:12 (Pym 74, 4849). -/
def v0_94 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Tav],
    [.He, .Mem, .NunFinal],
    [.Mem, .Mem, .Het, .Resh, .Tav],
    [.Bet, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Mem, .Ayin, .Bet, .Vav, .Resh],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Mem, .Tav, .Bet, .Vav, .Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Bet, .Shin, .Nun, .He],
    [.He, .He, .Yod, .Alef]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 74 ∧ verseTotal .Hebrew v0_94 = 4849 := ⟨rfl, rfl⟩

/-- Joshua 5:13 (Pym 97, 4731). -/
def v0_95 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .He, .Yod, .Vav, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Yod, .Shin, .Alef],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Yod, .Resh, .Alef],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Yod, .Shin],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .Het, .Resh, .Bet, .Vav],
    [.Shin, .Lamed, .Vav, .Pe, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.He, .Lamed, .Nun, .Vav],
    [.Alef, .Tav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Tsadi, .Resh, .Yod, .Nun, .Vav]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 97 ∧ verseTotal .Hebrew v0_95 = 4731 := ⟨rfl, rfl⟩

/-- Joshua 5:14 (Pym 76, 4368). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Tav, .He],
    [.Bet, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Mem, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Vav]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 76 ∧ verseTotal .Hebrew v0_96 = 4368 := ⟨rfl, rfl⟩

/-- Joshua 5:15 (Pym 71, 4812). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Shin, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Shin, .Lamed],
    [.Nun, .Ayin, .Lamed, .KafFinal],
    [.Mem, .Ayin, .Lamed],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .NunFinal]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 71 ∧ verseTotal .Hebrew v0_97 = 4812 := ⟨rfl, rfl⟩

/-- Joshua 6:1 (Pym 41, 2633). -/
def v0_98 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Samekh, .Gimel, .Resh, .Tav],
    [.Vav, .Mem, .Samekh, .Gimel, .Resh, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Tsadi, .Alef],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .Alef]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 41 ∧ verseTotal .Hebrew v0_98 = 2633 := ⟨rfl, rfl⟩

/-- Joshua 6:2 (Pym 50, 3218). -/
def v0_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 50 ∧ verseTotal .Hebrew v0_99 = 3218 := ⟨rfl, rfl⟩

/-- Joshua 6:3 (Pym 52, 5113). -/
def v0_100 : VerseOf .Hebrew := [
    [.Vav, .Samekh, .Bet, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Qof, .Yod, .PeFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Kaf, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 52 ∧ verseTotal .Hebrew v0_100 = 5113 := ⟨rfl, rfl⟩

/-- Joshua 6:4 (Pym 88, 6672). -/
def v0_101 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.He, .Yod, .Vav, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Tav, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 88 ∧ verseTotal .Hebrew v0_101 = 6672 := ⟨rfl, rfl⟩

/-- Joshua 6:5 (Pym 85, 5917). -/
def v0_102 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .Mem, .Shin, .KafFinal],
    [.Bet, .Qof, .Resh, .NunFinal],
    [.He, .Yod, .Vav, .Bet, .Lamed],
    [.Bet, .Shin, .Mem, .Ayin, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Yod, .Resh, .Yod, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Nun, .Pe, .Lamed, .He],
    [.Het, .Vav, .Mem, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Nun, .Gimel, .Dalet, .Vav]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 85 ∧ verseTotal .Hebrew v0_102 = 5917 := ⟨rfl, rfl⟩

/-- Joshua 6:6 (Pym 88, 5687). -/
def v0_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Yod, .Vav, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 88 ∧ verseTotal .Hebrew v0_103 = 5687 := ⟨rfl, rfl⟩

/-- Joshua 6:7 (Pym 47, 2327). -/
def v0_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 47 ∧ verseTotal .Hebrew v0_104 = 2327 := ⟨rfl, rfl⟩

/-- Joshua 6:8 (Pym 97, 6485). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.He, .Yod, .Vav, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Vav, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 97 ∧ verseTotal .Hebrew v0_105 = 6485 := ⟨rfl, rfl⟩

/-- Joshua 6:9 (Pym 64, 4438). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Tav, .Qof, .Ayin, .Vav],
    [.He, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .He, .Mem, .Alef, .Samekh, .PeFinal],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.He, .Alef, .Resh, .Vav, .NunFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Tav, .Qof, .Vav, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 64 ∧ verseTotal .Hebrew v0_106 = 4438 := ⟨rfl, rfl⟩

/-- Joshua 6:10 (Pym 81, 5500). -/
def v0_107 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Yod, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Vav, .He, .Resh, .Yod, .Ayin, .Tav, .MemFinal]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 81 ∧ verseTotal .Hebrew v0_107 = 5500 := ⟨rfl, rfl⟩

/-- Joshua 6:11 (Pym 48, 2181). -/
def v0_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Qof, .PeFinal],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Mem, .Het, .Nun, .He],
    [.Vav, .Yod, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Mem, .Het, .Nun, .He]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 48 ∧ verseTotal .Hebrew v0_108 = 2181 := ⟨rfl, rfl⟩

/-- Joshua 6:12 (Pym 35, 2208). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 35 ∧ verseTotal .Hebrew v0_109 = 2208 := ⟨rfl, rfl⟩

/-- Joshua 6:13 (Pym 117, 7376). -/
def v0_110 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Shin, .Bet, .Ayin, .He],
    [.Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.He, .Yod, .Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .He, .Het, .Lamed, .Vav, .TsadiFinal],
    [.He, .Lamed, .KafFinal],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .He, .Mem, .Alef, .Samekh, .PeFinal],
    [.He, .Lamed, .KafFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.He, .Vav, .Lamed, .KafFinal],
    [.Vav, .Tav, .Qof, .Vav, .Ayin],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 117 ∧ verseTotal .Hebrew v0_110 = 7376 := ⟨rfl, rfl⟩

/-- Joshua 6:14 (Pym 47, 3725). -/
def v0_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.He, .Mem, .Het, .Nun, .He],
    [.Kaf, .He],
    [.Ayin, .Shin, .Vav],
    [.Shin, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 47 ∧ verseTotal .Hebrew v0_111 = 3725 := ⟨rfl, rfl⟩

/-- Joshua 6:15 (Pym 84, 5498). -/
def v0_112 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Vav, .Yod, .Shin, .Kaf, .Mem, .Vav],
    [.Kaf, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Mem, .Shin, .Pe, .Tet],
    [.He, .Zayin, .He],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal],
    [.Resh, .Qof],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Samekh, .Bet, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Pe, .Ayin, .Mem, .Yod, .MemFinal]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 84 ∧ verseTotal .Hebrew v0_112 = 5498 := ⟨rfl, rfl⟩

/-- Joshua 6:16 (Pym 70, 5137). -/
def v0_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Pe, .Ayin, .MemFinal],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Tav, .Qof, .Ayin, .Vav],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Vav, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Resh, .Yod, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 70 ∧ verseTotal .Hebrew v0_113 = 5137 := ⟨rfl, rfl⟩

/-- Joshua 6:17 (Pym 83, 5887). -/
def v0_114 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.Het, .Resh, .MemFinal],
    [.He, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Resh, .Qof],
    [.Resh, .Het, .Bet],
    [.He, .Zayin, .Vav, .Nun, .He],
    [.Tav, .Het, .Yod, .He],
    [.He, .Yod, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Bet, .Bet, .Yod, .Tav],
    [.Kaf, .Yod],
    [.He, .Het, .Bet, .Alef, .Tav, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Vav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 83 ∧ verseTotal .Hebrew v0_114 = 5887 := ⟨rfl, rfl⟩

/-- Joshua 6:18 (Pym 66, 6615). -/
def v0_115 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Qof],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Mem, .Resh, .Vav],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Pe, .NunFinal],
    [.Tav, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Vav, .Shin, .Mem, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Het, .Resh, .MemFinal],
    [.Vav, .Ayin, .Kaf, .Resh, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Vav]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 66 ∧ verseTotal .Hebrew v0_115 = 6615 := ⟨rfl, rfl⟩

/-- Joshua 6:19 (Pym 46, 2119). -/
def v0_116 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.Nun, .Het, .Shin, .Tav],
    [.Vav, .Bet, .Resh, .Zayin, .Lamed],
    [.Qof, .Dalet, .Shin],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tsadi, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 46 ∧ verseTotal .Hebrew v0_116 = 2119 := ⟨rfl, rfl⟩

/-- Joshua 6:20 (Pym 104, 7891). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Tav, .Qof, .Ayin, .Vav],
    [.Bet, .Shin, .Pe, .Resh, .Vav, .Tav],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Qof, .Vav, .Lamed],
    [.He, .Shin, .Vav, .Pe, .Resh],
    [.Vav, .Yod, .Resh, .Yod, .Ayin, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Vav, .Tav, .Pe, .Lamed],
    [.He, .Het, .Vav, .Mem, .He],
    [.Tav, .Het, .Tav, .Yod, .He],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Ayin, .Yod, .Resh, .He],
    [.Alef, .Yod, .Shin],
    [.Nun, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 104 ∧ verseTotal .Hebrew v0_117 = 7891 := ⟨rfl, rfl⟩

/-- Joshua 6:21 (Pym 58, 4335). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Mem, .Nun, .Ayin, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Shin, .Vav, .Resh],
    [.Vav, .Shin, .He],
    [.Vav, .Het, .Mem, .Vav, .Resh],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 58 ∧ verseTotal .Hebrew v0_118 = 4335 := ⟨rfl, rfl⟩

/-- Joshua 6:22 (Pym 86, 6931). -/
def v0_119 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Alef, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Shin, .He],
    [.He, .Zayin, .Vav, .Nun, .He],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Shin, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .MemFinal],
    [.Lamed, .He]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 86 ∧ verseTotal .Hebrew v0_119 = 6931 := ⟨rfl, rfl⟩

/-- Joshua 6:23 (Pym 99, 6136). -/
def v0_120 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Mem, .Resh, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.Vav, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Shin, .Pe, .Het, .Vav, .Tav, .Yod, .He],
    [.He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Vav, .Yod, .Nun, .Yod, .Het, .Vav, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.Lamed, .Mem, .Het, .Nun, .He],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 99 ∧ verseTotal .Hebrew v0_120 = 6136 := ⟨rfl, rfl⟩

/-- Joshua 6:24 (Pym 61, 4554). -/
def v0_121 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Shin, .Resh, .Pe, .Vav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Resh, .Qof],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Zayin, .He, .Bet],
    [.Vav, .Kaf, .Lamed, .Yod],
    [.He, .Nun, .Het, .Shin, .Tav],
    [.Vav, .He, .Bet, .Resh, .Zayin, .Lamed],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Vav, .Tsadi, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 61 ∧ verseTotal .Hebrew v0_121 = 4554 := ⟨rfl, rfl⟩

/-- Joshua 6:25 (Pym 101, 7380). -/
def v0_122 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Resh, .Het, .Bet],
    [.He, .Zayin, .Vav, .Nun, .He],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .He],
    [.He, .Het, .Yod, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Tav, .Shin, .Bet],
    [.Bet, .Qof, .Resh, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.He, .Het, .Bet, .Yod, .Alef, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 101 ∧ verseTotal .Hebrew v0_122 = 7380 := ⟨rfl, rfl⟩

/-- Joshua 6:26 (Pym 92, 6230). -/
def v0_123 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Resh, .Vav, .Resh],
    [.He, .Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Vav, .Bet, .Nun, .He],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Bet, .Bet, .Kaf, .Resh, .Vav],
    [.Yod, .Yod, .Samekh, .Dalet, .Nun, .He],
    [.Vav, .Bet, .Tsadi, .Ayin, .Yod, .Resh, .Vav],
    [.Yod, .Tsadi, .Yod, .Bet],
    [.Dalet, .Lamed, .Tav, .Yod, .He]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 92 ∧ verseTotal .Hebrew v0_123 = 6230 := ⟨rfl, rfl⟩

/-- Joshua 6:27 (Pym 30, 1644). -/
def v0_124 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .He, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 30 ∧ verseTotal .Hebrew v0_124 = 1644 := ⟨rfl, rfl⟩

/-- Joshua 7:1 (Pym 79, 3476). -/
def v0_125 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Ayin, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Ayin, .Lamed],
    [.Bet, .Het, .Resh, .MemFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Kaf, .NunFinal],
    [.Bet, .NunFinal],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Bet, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Vav, .Yod, .Het, .Resh],
    [.Alef, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 79 ∧ verseTotal .Hebrew v0_125 = 3476 := ⟨rfl, rfl⟩

/-- Joshua 7:2 (Pym 95, 6173). -/
def v0_126 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Yod, .Resh, .Yod, .Het, .Vav],
    [.He, .Ayin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Vav, .NunFinal],
    [.Mem, .Qof, .Dalet, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Vav, .Resh, .Gimel, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Gimel, .Lamed, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 95 ∧ verseTotal .Hebrew v0_126 = 6173 := ⟨rfl, rfl⟩

/-- Joshua 7:3 (Pym 93, 5651). -/
def v0_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Alef, .Vav],
    [.Kaf, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Gimel, .Ayin],
    [.Shin, .Mem, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Tet],
    [.He, .Mem, .He]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 93 ∧ verseTotal .Hebrew v0_127 = 5651 := ⟨rfl, rfl⟩

/-- Joshua 7:4 (Pym 42, 2942). -/
def v0_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Mem, .He],
    [.Kaf, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 42 ∧ verseTotal .Hebrew v0_128 = 2942 := ⟨rfl, rfl⟩

/-- Joshua 7:5 (Pym 78, 4667). -/
def v0_129 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Mem, .He, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod],
    [.Kaf, .Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Shin, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Shin, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.He, .Shin, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Bet, .Mem, .Vav, .Resh, .Dalet],
    [.Vav, .Yod, .Mem, .Samekh],
    [.Lamed, .Bet, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 78 ∧ verseTotal .Hebrew v0_129 = 4667 := ⟨rfl, rfl⟩

/-- Joshua 7:6 (Pym 75, 4874). -/
def v0_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Shin, .Mem, .Lamed, .Tav, .Yod, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Resh, .Tsadi, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet],
    [.He, .Vav, .Alef],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .MemFinal]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 75 ∧ verseTotal .Hebrew v0_130 = 4874 := ⟨rfl, rfl⟩

/-- Joshua 7:7 (Pym 94, 5700). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Mem, .He],
    [.He, .Ayin, .Bet, .Resh, .Tav],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Tav, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .He, .Alef, .Bet, .Yod, .Dalet, .Nun, .Vav],
    [.Vav, .Lamed, .Vav],
    [.He, .Vav, .Alef, .Lamed, .Nun, .Vav],
    [.Vav, .Nun, .Shin, .Bet],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 94 ∧ verseTotal .Hebrew v0_131 = 5700 := ⟨rfl, rfl⟩

/-- Joshua 7:8 (Pym 38, 2278). -/
def v0_132 : VerseOf .Hebrew := [
    [.Bet, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Mem, .He],
    [.Alef, .Mem, .Resh],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Resh, .PeFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 38 ∧ verseTotal .Hebrew v0_132 = 2278 := ⟨rfl, rfl⟩

/-- Joshua 7:9 (Pym 68, 4695). -/
def v0_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Samekh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .He, .Kaf, .Resh, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Nun, .Vav],
    [.Mem, .NunFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .He],
    [.Tav, .Ayin, .Shin, .He],
    [.Lamed, .Shin, .Mem, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 68 ∧ verseTotal .Hebrew v0_133 = 4695 := ⟨rfl, rfl⟩

/-- Joshua 7:10 (Pym 37, 1808). -/
def v0_134 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Qof, .MemFinal],
    [.Lamed, .KafFinal],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.Alef, .Tav, .He],
    [.Nun, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 37 ∧ verseTotal .Hebrew v0_134 = 1808 := ⟨rfl, rfl⟩

/-- Joshua 7:11 (Pym 73, 4904). -/
def v0_135 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Gimel, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Lamed, .Qof, .Het, .Vav],
    [.Mem, .NunFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Gimel, .Nun, .Bet, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Het, .Shin, .Vav],
    [.Vav, .Gimel, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Bet, .Kaf, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 73 ∧ verseTotal .Hebrew v0_135 = 4904 := ⟨rfl, rfl⟩

/-- Joshua 7:12 (Pym 91, 4479). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Ayin, .Resh, .PeFinal],
    [.Yod, .Pe, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Lamed, .Het, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Samekh, .Yod, .PeFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Mem, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Yod, .Dalet, .Vav],
    [.He, .Het, .Resh, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 91 ∧ verseTotal .Hebrew v0_136 = 4479 := ⟨rfl, rfl⟩

/-- Joshua 7:13 (Pym 95, 6762). -/
def v0_137 : VerseOf .Hebrew := [
    [.Qof, .MemFinal],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.He, .Tav, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Mem, .Het, .Resh],
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Het, .Resh, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Tav, .Vav, .Kaf, .Lamed],
    [.Lamed, .Qof, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.He, .Samekh, .Yod, .Resh, .Kaf, .MemFinal],
    [.He, .Het, .Resh, .MemFinal],
    [.Mem, .Qof, .Resh, .Bet, .Kaf, .MemFinal]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 95 ∧ verseTotal .Hebrew v0_137 = 6762 := ⟨rfl, rfl⟩

/-- Joshua 7:14 (Pym 107, 7619). -/
def v0_138 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.He, .Shin, .Bet, .Tet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Dalet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Qof, .Resh, .Bet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Vav, .He, .Mem, .Shin, .Pe, .Het, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Dalet, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Qof, .Resh, .Bet],
    [.Lamed, .Bet, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Yod, .Lamed, .Kaf, .Dalet, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Qof, .Resh, .Bet],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 107 ∧ verseTotal .Hebrew v0_138 = 7619 := ⟨rfl, rfl⟩

/-- Joshua 7:15 (Pym 64, 5061). -/
def v0_139 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.He, .Nun, .Lamed, .Kaf, .Dalet],
    [.Bet, .Het, .Resh, .MemFinal],
    [.Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Nun, .Bet, .Lamed, .He],
    [.Bet, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 64 ∧ verseTotal .Hebrew v0_139 = 5061 := ⟨rfl, rfl⟩

/-- Joshua 7:16 (Pym 45, 3099). -/
def v0_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Shin, .Bet, .Tet],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 45 ∧ verseTotal .Hebrew v0_140 = 3099 := ⟨rfl, rfl⟩

/-- Joshua 7:17 (Pym 66, 5261). -/
def v0_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Zayin, .Resh, .Het, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Mem, .Shin, .Pe, .Het, .Tav],
    [.He, .Zayin, .Resh, .Het, .Yod],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Zayin, .Bet, .Dalet, .Yod]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 66 ∧ verseTotal .Hebrew v0_141 = 5261 := ⟨rfl, rfl⟩

/-- Joshua 7:18 (Pym 51, 2410). -/
def v0_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Bet],
    [.Alef, .Tav],
    [.Bet, .Yod, .Tav, .Vav],
    [.Lamed, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Ayin, .Kaf, .NunFinal],
    [.Bet, .NunFinal],
    [.Kaf, .Resh, .Mem, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Bet, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Lamed, .Mem, .Tet, .He],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 51 ∧ verseTotal .Hebrew v0_142 = 2410 := ⟨rfl, rfl⟩

/-- Joshua 7:19 (Pym 74, 4401). -/
def v0_143 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Ayin, .Kaf, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Shin, .Yod, .MemFinal],
    [.Nun, .Alef],
    [.Kaf, .Bet, .Vav, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Tav, .Vav, .Dalet, .He],
    [.Vav, .He, .Gimel, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Mem, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 74 ∧ verseTotal .Hebrew v0_143 = 4401 := ⟨rfl, rfl⟩

/-- Joshua 7:20 (Pym 61, 4231). -/
def v0_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Ayin, .Kaf, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Mem, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Vav, .Kaf, .Zayin, .Alef, .Tav],
    [.Ayin, .Shin, .Yod, .Tav, .Yod]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 61 ∧ verseTotal .Hebrew v0_144 = 4231 := ⟨rfl, rfl⟩

/-- Joshua 7:21 (Pym 108, 7417). -/
def v0_145 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Resh, .Alef, .He],
    [.Bet, .Shin, .Lamed, .Lamed],
    [.Alef, .Dalet, .Resh, .Tav],
    [.Shin, .Nun, .Ayin, .Resh],
    [.Alef, .Het, .Tav],
    [.Tet, .Vav, .Bet, .He],
    [.Vav, .Mem, .Alef, .Tav, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Kaf, .Samekh, .PeFinal],
    [.Vav, .Lamed, .Shin, .Vav, .NunFinal],
    [.Zayin, .He, .Bet],
    [.Alef, .Het, .Dalet],
    [.Het, .Mem, .Shin, .Yod, .MemFinal],
    [.Shin, .Qof, .Lamed, .Yod, .MemFinal],
    [.Mem, .Shin, .Qof, .Lamed, .Vav],
    [.Vav, .Alef, .Het, .Mem, .Dalet, .MemFinal],
    [.Vav, .Alef, .Qof, .Het, .MemFinal],
    [.Vav, .He, .Nun, .MemFinal],
    [.Tet, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .He, .Lamed, .Yod],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Het, .Tav, .Yod, .He]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 108 ∧ verseTotal .Hebrew v0_145 = 7417 := ⟨rfl, rfl⟩

/-- Joshua 7:22 (Pym 50, 2458). -/
def v0_146 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Lamed, .Alef, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Resh, .Tsadi, .Vav],
    [.He, .Alef, .He, .Lamed, .He],
    [.Vav, .He, .Nun, .He],
    [.Tet, .Mem, .Vav, .Nun, .He],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Vav, .He, .Kaf, .Samekh, .PeFinal],
    [.Tav, .Het, .Tav, .Yod, .He]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 50 ∧ verseTotal .Hebrew v0_146 = 2458 := ⟨rfl, rfl⟩

/-- Joshua 7:23 (Pym 53, 2296). -/
def v0_147 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav, .MemFinal],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .He, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Tsadi, .Qof, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 53 ∧ verseTotal .Hebrew v0_147 = 2296 := ⟨rfl, rfl⟩

/-- Joshua 7:24 (Pym 124, 10433). -/
def v0_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Ayin, .Kaf, .NunFinal],
    [.Bet, .NunFinal],
    [.Zayin, .Resh, .Het],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Samekh, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Dalet, .Resh, .Tav],
    [.Vav, .Alef, .Tav],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.He, .Zayin, .He, .Bet],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Shin, .Vav, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Alef, .Nun, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .He, .Lamed, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Mem, .Qof],
    [.Ayin, .Kaf, .Vav, .Resh]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 124 ∧ verseTotal .Hebrew v0_148 = 10433 := ⟨rfl, rfl⟩

/-- Joshua 7:25 (Pym 80, 5280). -/
def v0_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .He],
    [.Ayin, .Kaf, .Resh, .Tav, .Nun, .Vav],
    [.Yod, .Ayin, .Kaf, .Resh, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Resh, .Gimel, .Mem, .Vav],
    [.Alef, .Tav, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Vav, .Yod, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Yod, .Samekh, .Qof, .Lamed, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Bet, .Nun, .Yod, .MemFinal]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 80 ∧ verseTotal .Hebrew v0_149 = 5280 := ⟨rfl, rfl⟩

/-- Joshua 7:26 (Pym 80, 3031). -/
def v0_150 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .Lamed],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Het, .Resh, .Vav, .NunFinal],
    [.Alef, .Pe, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Shin, .MemFinal],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Ayin, .Mem, .Qof],
    [.Ayin, .Kaf, .Vav, .Resh],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 80 ∧ verseTotal .Hebrew v0_150 = 3031 := ⟨rfl, rfl⟩

/-- Joshua 8:1 (Pym 94, 7059). -/
def v0_151 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Qof, .Het],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Qof, .Vav, .MemFinal],
    [.Ayin, .Lamed, .He],
    [.He, .Ayin, .Yod],
    [.Resh, .Alef, .He],
    [.Nun, .Tav, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Resh, .Vav],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .Vav]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 94 ∧ verseTotal .Hebrew v0_151 = 7059 := ⟨rfl, rfl⟩

/-- Joshua 8:2 (Pym 71, 5528). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Ayin, .Yod],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Lamed, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Resh, .Qof],
    [.Shin, .Lamed, .Lamed, .He],
    [.Vav, .Bet, .He, .Mem, .Tav, .He],
    [.Tav, .Bet, .Zayin, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Yod, .MemFinal],
    [.Lamed, .KafFinal],
    [.Alef, .Resh, .Bet],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 71 ∧ verseTotal .Hebrew v0_152 = 5528 := ⟨rfl, rfl⟩

/-- Joshua 8:3 (Pym 68, 3924). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Lamed, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Yod],
    [.Vav, .Yod, .Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Lamed, .PeFinal],
    [.Alef, .Yod, .Shin],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Lamed, .Yod, .Lamed, .He]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 68 ∧ verseTotal .Hebrew v0_153 = 3924 := ⟨rfl, rfl⟩

/-- Joshua 8:4 (Pym 67, 4505). -/
def v0_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Alef, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Resh, .Bet, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Het, .Yod, .Qof, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Mem, .Alef, .Dalet],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed, .Kaf, .MemFinal],
    [.Nun, .Kaf, .Nun, .Yod, .MemFinal]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 67 ∧ verseTotal .Hebrew v0_154 = 4505 := ⟨rfl, rfl⟩

/-- Joshua 8:5 (Pym 64, 4234). -/
def v0_155 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Yod],
    [.Nun, .Qof, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Yod],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Nun, .Samekh, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 64 ∧ verseTotal .Hebrew v0_155 = 4234 := ⟨rfl, rfl⟩

/-- Joshua 8:6 (Pym 67, 3994). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod, .Nun, .Vav],
    [.Ayin, .Dalet],
    [.He, .Tav, .Yod, .Qof, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Nun, .Samekh, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Nun, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Vav, .Nun, .Samekh, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 67 ∧ verseTotal .Hebrew v0_156 = 3994 := ⟨rfl, rfl⟩

/-- Joshua 8:7 (Pym 47, 3609). -/
def v0_157 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Tav, .Qof, .Mem, .Vav],
    [.Mem, .He, .Alef, .Vav, .Resh, .Bet],
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 47 ∧ verseTotal .Hebrew v0_157 = 3609 := ⟨rfl, rfl⟩

/-- Joshua 8:8 (Pym 54, 5679). -/
def v0_158 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Tav, .Pe, .Shin, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Tav, .Tsadi, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Shin],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Resh, .Alef, .Vav],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 54 ∧ verseTotal .Hebrew v0_158 = 5679 := ⟨rfl, rfl⟩

/-- Joshua 8:9 (Pym 74, 3442). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Alef, .Resh, .Bet],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod],
    [.Vav, .Yod, .Lamed, .NunFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 74 ∧ verseTotal .Hebrew v0_159 = 3442 := ⟨rfl, rfl⟩

/-- Joshua 8:10 (Pym 51, 2999). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .Yod, .Pe, .Qof, .Dalet],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Zayin, .Qof, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.He, .Ayin, .Yod]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 51 ∧ verseTotal .Hebrew v0_160 = 2999 := ⟨rfl, rfl⟩

/-- Joshua 8:11 (Pym 66, 2706). -/
def v0_161 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Nun, .Gimel, .Dalet],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Yod],
    [.Vav, .He, .Gimel, .Yod],
    [.Bet, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Yod]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 66 ∧ verseTotal .Hebrew v0_161 = 2706 := ⟨rfl, rfl⟩

/-- Joshua 8:12 (Pym 50, 3428). -/
def v0_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Kaf, .Het, .Mem, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Resh, .Bet],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Ayin, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 50 ∧ verseTotal .Hebrew v0_162 = 3428 := ⟨rfl, rfl⟩

/-- Joshua 8:13 (Pym 70, 4302). -/
def v0_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Qof, .Bet, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Mem, .Qof]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 70 ∧ verseTotal .Hebrew v0_163 = 4302 := ⟨rfl, rfl⟩

/-- Joshua 8:14 (Pym 105, 5408). -/
def v0_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Yod],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Kaf, .Yod, .Mem, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .He, .Vav, .Alef],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Bet],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Het, .Resh, .Yod],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 105 ∧ verseTotal .Hebrew v0_164 = 5408 := ⟨rfl, rfl⟩

/-- Joshua 8:15 (Pym 38, 1955). -/
def v0_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Gimel, .Ayin, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 38 ∧ verseTotal .Hebrew v0_165 = 1955 := ⟨rfl, rfl⟩

/-- Joshua 8:16 (Pym 55, 3588). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Zayin, .Ayin, .Qof, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Lamed, .Resh, .Dalet, .PeFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Nun, .Tav, .Qof, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 55 ∧ verseTotal .Hebrew v0_166 = 3588 := ⟨rfl, rfl⟩

/-- Joshua 8:17 (Pym 69, 5181). -/
def v0_167 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Alef, .Yod, .Shin],
    [.Bet, .Ayin, .Yod],
    [.Vav, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Ayin, .Zayin, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Pe, .Tav, .Vav, .Het, .He],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 69 ∧ verseTotal .Hebrew v0_167 = 5181 := ⟨rfl, rfl⟩

/-- Joshua 8:18 (Pym 75, 3433). -/
def v0_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Nun, .Tet, .He],
    [.Bet, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Tav, .Nun, .Nun, .He],
    [.Vav, .Yod, .Tet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 75 ∧ verseTotal .Hebrew v0_168 = 3433 := ⟨rfl, rfl⟩

/-- Joshua 8:19 (Pym 69, 3834). -/
def v0_169 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Vav, .Resh, .Bet],
    [.Qof, .MemFinal],
    [.Mem, .He, .Resh, .He],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Yod, .Resh, .Vav, .Tsadi, .Vav],
    [.Kaf, .Nun, .Tet, .Vav, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav, .He],
    [.Vav, .Yod, .Mem, .He, .Resh, .Vav],
    [.Vav, .Yod, .Tsadi, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 69 ∧ verseTotal .Hebrew v0_169 = 3834 := ⟨rfl, rfl⟩

/-- Joshua 8:20 (Pym 90, 3769). -/
def v0_170 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .He, .Nun, .He],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Shin, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Shin, .Mem, .Yod, .Mem, .He],
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Bet, .He, .MemFinal],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Nun, .Vav, .Samekh],
    [.He, .Nun, .He],
    [.Vav, .He, .Nun, .He],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Nun, .Samekh],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Nun, .He, .Pe, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Resh, .Vav, .Dalet, .PeFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 90 ∧ verseTotal .Hebrew v0_170 = 3769 := ⟨rfl, rfl⟩

/-- Joshua 8:21 (Pym 63, 4238). -/
def v0_171 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Dalet],
    [.He, .Alef, .Resh, .Bet],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Kaf, .Yod],
    [.Ayin, .Lamed, .He],
    [.Ayin, .Shin, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 63 ∧ verseTotal .Hebrew v0_171 = 4238 := ⟨rfl, rfl⟩

/-- Joshua 8:22 (Pym 78, 4719). -/
def v0_172 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Yod, .Tsadi, .Alef, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Lamed, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Zayin, .He],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Pe, .Lamed, .Yod, .Tet]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 78 ∧ verseTotal .Hebrew v0_172 = 4719 := ⟨rfl, rfl⟩

/-- Joshua 8:23 (Pym 31, 2539). -/
def v0_173 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Yod],
    [.Tav, .Pe, .Shin, .Vav],
    [.Het, .Yod],
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 31 ∧ verseTotal .Hebrew v0_173 = 2539 := ⟨rfl, rfl⟩

/-- Joshua 8:24 (Pym 95, 6426). -/
def v0_174 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Resh, .Gimel],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Yod],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Resh, .Dalet, .Pe, .Vav, .MemFinal],
    [.Bet, .Vav],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Kaf, .Lamed, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Ayin, .Yod],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 95 ∧ verseTotal .Hebrew v0_174 = 6426 := ⟨rfl, rfl⟩

/-- Joshua 8:25 (Pym 49, 2685). -/
def v0_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Mem, .Alef, .Yod, .Shin],
    [.Vav, .Ayin, .Dalet],
    [.Alef, .Shin, .He],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh],
    [.Alef, .Lamed, .PeFinal],
    [.Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Ayin, .Yod]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 49 ∧ verseTotal .Hebrew v0_175 = 2685 := ⟨rfl, rfl⟩

/-- Joshua 8:26 (Pym 48, 3118). -/
def v0_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.He, .Shin, .Yod, .Bet],
    [.Yod, .Dalet, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .He],
    [.Bet, .Kaf, .Yod, .Dalet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Shin, .Resh],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Ayin, .Yod]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 48 ∧ verseTotal .Hebrew v0_176 = 3118 := ⟨rfl, rfl⟩

/-- Joshua 8:27 (Pym 52, 3313). -/
def v0_177 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.He, .Bet, .He, .Mem, .He],
    [.Vav, .Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .He, .Yod, .Alef],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 52 ∧ verseTotal .Hebrew v0_177 = 3313 := ⟨rfl, rfl⟩

/-- Joshua 8:28 (Pym 40, 2957). -/
def v0_178 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .He],
    [.Tav, .Lamed],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 40 ∧ verseTotal .Hebrew v0_178 = 2957 := ⟨rfl, rfl⟩

/-- Joshua 8:29 (Pym 113, 7442). -/
def v0_179 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Yod],
    [.Tav, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Ayin, .TsadiFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Tav],
    [.He, .Ayin, .Resh, .Bet],
    [.Vav, .Kaf, .Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Resh, .Yod, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Ayin, .TsadiFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Alef, .Lamed],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .Yod, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Gimel, .Lamed],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 113 ∧ verseTotal .Hebrew v0_179 = 7442 := ⟨rfl, rfl⟩

/-- Joshua 8:30 (Pym 36, 1485). -/
def v0_180 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Bet, .Nun, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Zayin, .Bet, .Het],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .He, .Resh],
    [.Ayin, .Yod, .Bet, .Lamed]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 36 ∧ verseTotal .Hebrew v0_180 = 1485 := ⟨rfl, rfl⟩

/-- Joshua 8:31 (Pym 104, 7490). -/
def v0_181 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Mem, .Zayin, .Bet, .Het],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Nun, .Yod, .PeFinal],
    [.Ayin, .Lamed, .Yod, .He, .NunFinal],
    [.Bet, .Resh, .Zayin, .Lamed],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Zayin, .Bet, .Het, .Vav],
    [.Shin, .Lamed, .Mem, .Yod, .MemFinal]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 104 ∧ verseTotal .Hebrew v0_181 = 7490 := ⟨rfl, rfl⟩

/-- Joshua 8:32 (Pym 46, 4829). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Shin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .Nun, .He],
    [.Tav, .Vav, .Resh, .Tav],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 46 ∧ verseTotal .Hebrew v0_182 = 4829 := ⟨rfl, rfl⟩

/-- Joshua 8:33 (Pym 151, 8477). -/
def v0_183 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Zayin, .Qof, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Tet, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .Vav],
    [.Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Zayin, .He],
    [.Vav, .Mem, .Zayin, .He],
    [.Lamed, .Alef, .Resh, .Vav, .NunFinal],
    [.Nun, .Gimel, .Dalet],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Nun, .Shin, .Alef, .Yod],
    [.Alef, .Resh, .Vav, .NunFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Gimel, .Resh],
    [.Kaf, .Alef, .Zayin, .Resh, .Het],
    [.Het, .Tsadi, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.He, .Resh],
    [.Gimel, .Resh, .Zayin, .Yod, .MemFinal],
    [.Vav, .He, .Het, .Tsadi, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.He, .Resh],
    [.Ayin, .Yod, .Bet, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Bet, .Resh, .KafFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 151 ∧ verseTotal .Hebrew v0_183 = 8477 := ⟨rfl, rfl⟩

/-- Joshua 8:34 (Pym 51, 3748). -/
def v0_184 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Tav, .Vav, .Resh, .He],
    [.He, .Bet, .Resh, .Kaf, .He],
    [.Vav, .He, .Qof, .Lamed, .Lamed, .He],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.He, .Tav, .Vav, .Resh, .He]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 51 ∧ verseTotal .Hebrew v0_184 = 3748 := ⟨rfl, rfl⟩

/-- Joshua 8:35 (Pym 69, 4430). -/
def v0_185 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Nun, .Gimel, .Dalet],
    [.Kaf, .Lamed],
    [.Qof, .He, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tet, .PeFinal],
    [.Vav, .He, .Gimel, .Resh],
    [.He, .He, .Lamed, .KafFinal],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 69 ∧ verseTotal .Hebrew v0_185 = 4430 := ⟨rfl, rfl⟩

/-- Joshua 9:1 (Pym 95, 4155). -/
def v0_186 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Bet, .He, .Resh],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Het, .Vav, .PeFinal],
    [.He, .Yod, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.He, .Het, .Tav, .Yod],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 95 ∧ verseTotal .Hebrew v0_186 = 4155 := ⟨rfl, rfl⟩

/-- Joshua 9:2 (Pym 36, 2011). -/
def v0_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Pe, .He],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 36 ∧ verseTotal .Hebrew v0_187 = 2011 := ⟨rfl, rfl⟩

/-- Joshua 9:3 (Pym 37, 2923). -/
def v0_188 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Lamed, .Ayin, .Yod]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 37 ∧ verseTotal .Hebrew v0_188 = 2923 := ⟨rfl, rfl⟩

/-- Joshua 9:4 (Pym 75, 3679). -/
def v0_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.Bet, .Ayin, .Resh, .Mem, .He],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Tsadi, .Tet, .Yod, .Resh, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Bet, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Het, .Mem, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Alef, .Dalet, .Vav, .Tav],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Mem, .Bet, .Qof, .Ayin, .Yod, .MemFinal],
    [.Vav, .Mem, .Tsadi, .Resh, .Resh, .Yod, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 75 ∧ verseTotal .Hebrew v0_189 = 3679 := ⟨rfl, rfl⟩

/-- Joshua 9:5 (Pym 60, 3971). -/
def v0_190 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Ayin, .Lamed, .Vav, .Tav],
    [.Bet, .Lamed, .Vav, .Tav],
    [.Vav, .Mem, .Tet, .Lamed, .Alef, .Vav, .Tav],
    [.Bet, .Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Shin, .Lamed, .Mem, .Vav, .Tav],
    [.Bet, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Lamed, .Het, .MemFinal],
    [.Tsadi, .Yod, .Dalet, .MemFinal],
    [.Yod, .Bet, .Shin],
    [.He, .Yod, .He],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 60 ∧ verseTotal .Hebrew v0_190 = 3971 := ⟨rfl, rfl⟩

/-- Joshua 9:6 (Pym 73, 4417). -/
def v0_191 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Bet, .Alef, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 73 ∧ verseTotal .Hebrew v0_191 = 4417 := ⟨rfl, rfl⟩

/-- Joshua 9:7 (Pym 51, 3586). -/
def v0_192 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Het, .Vav, .Yod],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Bet, .Qof, .Resh, .Bet, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Vav, .Shin, .Bet],
    [.Vav, .Alef, .Yod, .KafFinal],
    [.Alef, .Kaf, .Resh, .Vav, .Tav],
    [.Lamed, .KafFinal],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 51 ∧ verseTotal .Hebrew v0_192 = 3586 := ⟨rfl, rfl⟩

/-- Joshua 9:8 (Pym 51, 2637). -/
def v0_193 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Alef, .Vav]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 51 ∧ verseTotal .Hebrew v0_193 = 2637 := ⟨rfl, rfl⟩

/-- Joshua 9:9 (Pym 70, 4209). -/
def v0_194 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Resh, .Het, .Vav, .Qof, .He],
    [.Mem, .Alef, .Dalet],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Lamed, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 70 ∧ verseTotal .Hebrew v0_194 = 4209 := ⟨rfl, rfl⟩

/-- Joshua 9:10 (Pym 72, 6184). -/
def v0_195 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Shin, .Nun, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Lamed, .Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Lamed, .Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 72 ∧ verseTotal .Hebrew v0_195 = 6184 := ⟨rfl, rfl⟩

/-- Joshua 9:11 (Pym 97, 5814). -/
def v0_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Zayin, .Qof, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Alef, .Resh, .Tsadi, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Het, .Vav],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Tsadi, .Yod, .Dalet, .He],
    [.Lamed, .Dalet, .Resh, .KafFinal],
    [.Vav, .Lamed, .Kaf, .Vav],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Bet, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Nun, .Vav],
    [.Bet, .Resh, .Yod, .Tav]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 97 ∧ verseTotal .Hebrew v0_196 = 5814 := ⟨rfl, rfl⟩

/-- Joshua 9:12 (Pym 62, 3552). -/
def v0_197 : VerseOf .Hebrew := [
    [.Zayin, .He],
    [.Lamed, .Het, .Mem, .Nun, .Vav],
    [.Het, .MemFinal],
    [.He, .Tsadi, .Tet, .Yod, .Dalet, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Yod, .Bet, .Shin],
    [.Vav, .He, .Yod, .He],
    [.Nun, .Qof, .Dalet, .Yod, .MemFinal]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 62 ∧ verseTotal .Hebrew v0_197 = 3552 := ⟨rfl, rfl⟩

/-- Joshua 9:13 (Pym 68, 3877). -/
def v0_198 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Nun, .Alef, .Dalet, .Vav, .Tav],
    [.He, .Yod, .Yod, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef, .Nun, .Vav],
    [.Het, .Dalet, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Nun, .He],
    [.He, .Tav, .Bet, .Qof, .Ayin, .Vav],
    [.Vav, .Alef, .Lamed, .He],
    [.Shin, .Lamed, .Mem, .Vav, .Tav, .Yod, .Nun, .Vav],
    [.Vav, .Nun, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Lamed, .Vav],
    [.Mem, .Resh, .Bet],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 68 ∧ verseTotal .Hebrew v0_198 = 3877 := ⟨rfl, rfl⟩

/-- Joshua 9:14 (Pym 31, 1611). -/
def v0_199 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Yod, .Dalet, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Shin, .Alef, .Lamed, .Vav]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 31 ∧ verseTotal .Hebrew v0_199 = 1611 := ⟨rfl, rfl⟩

/-- Joshua 9:15 (Pym 52, 3969). -/
def v0_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Het, .Yod, .Vav, .Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 52 ∧ verseTotal .Hebrew v0_200 = 3969 := ⟨rfl, rfl⟩

/-- Joshua 9:16 (Pym 66, 5058). -/
def v0_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Tsadi, .He],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.He, .MemFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Bet, .Qof, .Resh, .Bet, .Vav],
    [.He, .MemFinal],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 66 ∧ verseTotal .Hebrew v0_201 = 5058 := ⟨rfl, rfl⟩

/-- Joshua 9:17 (Pym 69, 4298). -/
def v0_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Vav, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .He, .Kaf, .Pe, .Yod, .Resh, .He],
    [.Vav, .Bet, .Alef, .Resh, .Vav, .Tav],
    [.Vav, .Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 69 ∧ verseTotal .Hebrew v0_202 = 4298 := ⟨rfl, rfl⟩

/-- Joshua 9:18 (Pym 68, 3066). -/
def v0_203 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Kaf, .Vav, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.He, .Ayin, .Dalet, .He],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Ayin, .Lamed],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 68 ∧ verseTotal .Hebrew v0_203 = 3066 := ⟨rfl, rfl⟩

/-- Joshua 9:19 (Pym 68, 2995). -/
def v0_204 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Kaf, .Lamed],
    [.Lamed, .Nun, .Gimel, .Ayin],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 68 ∧ verseTotal .Hebrew v0_204 = 2995 := ⟨rfl, rfl⟩

/-- Joshua 9:20 (Pym 54, 3434). -/
def v0_205 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Ayin, .Shin, .He],
    [.Lamed, .He, .MemFinal],
    [.Vav, .He, .Het, .Yod, .He],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Qof, .Tsadi, .PeFinal],
    [.Ayin, .Lamed],
    [.He, .Shin, .Bet, .Vav, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Nun, .Vav],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 54 ∧ verseTotal .Hebrew v0_205 = 3434 := ⟨rfl, rfl⟩

/-- Joshua 9:21 (Pym 68, 2872). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .Vav],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Het, .Tet, .Bet, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Shin, .Alef, .Bet, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .Dalet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .He, .MemFinal],
    [.He, .Nun, .Shin, .Yod, .Alef, .Yod, .MemFinal]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 68 ∧ verseTotal .Hebrew v0_206 = 2872 := ⟨rfl, rfl⟩

/-- Joshua 9:22 (Pym 75, 4648). -/
def v0_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Mem, .He],
    [.Resh, .Mem, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Resh, .Het, .Vav, .Qof, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Kaf, .MemFinal],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Bet, .Qof, .Resh, .Bet, .Nun, .Vav],
    [.Yod, .Shin, .Bet, .Yod, .MemFinal]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 75 ∧ verseTotal .Hebrew v0_207 = 4648 := ⟨rfl, rfl⟩

/-- Joshua 9:23 (Pym 51, 3364). -/
def v0_208 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Alef, .Resh, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Mem, .Kaf, .MemFinal],
    [.Ayin, .Bet, .Dalet],
    [.Vav, .Het, .Tet, .Bet, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Shin, .Alef, .Bet, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 51 ∧ verseTotal .Hebrew v0_208 = 3364 := ⟨rfl, rfl⟩

/-- Joshua 9:24 (Pym 133, 9219). -/
def v0_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Kaf, .Yod],
    [.He, .Gimel, .Dalet],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .He, .Shin, .Mem, .Yod, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Yod, .Resh, .Alef],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Nun, .Pe, .Shin, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Nun, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 133 ∧ verseTotal .Hebrew v0_209 = 9219 := ⟨rfl, rfl⟩

/-- Joshua 9:25 (Pym 38, 2630). -/
def v0_210 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Kaf, .Tet, .Vav, .Bet],
    [.Vav, .Kaf, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Nun, .Vav],
    [.Ayin, .Shin, .He]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 38 ∧ verseTotal .Hebrew v0_210 = 2630 := ⟨rfl, rfl⟩

/-- Joshua 9:26 (Pym 36, 2062). -/
def v0_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Lamed],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Yod, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.He, .Resh, .Gimel, .Vav, .MemFinal]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 36 ∧ verseTotal .Hebrew v0_211 = 2062 := ⟨rfl, rfl⟩

/-- Joshua 9:27 (Pym 71, 2943). -/
def v0_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Het, .Tet, .Bet, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Shin, .Alef, .Bet, .Yod],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Dalet, .He],
    [.Vav, .Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Het, .Resh]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 71 ∧ verseTotal .Hebrew v0_212 = 2943 := ⟨rfl, rfl⟩

/-- Joshua 10:1 (Pym 114, 6816). -/
def v0_213 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Kaf, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod],
    [.Vav, .Yod, .Het, .Resh, .Yod, .Mem, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Yod, .Resh, .Yod, .Het, .Vav],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Yod],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Kaf, .Yod],
    [.He, .Shin, .Lamed, .Yod, .Mem, .Vav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Bet, .Qof, .Resh, .Bet, .MemFinal]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 114 ∧ verseTotal .Hebrew v0_213 = 6816 := ⟨rfl, rfl⟩

/-- Joshua 10:2 (Pym 66, 2568). -/
def v0_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Alef, .Dalet],
    [.Kaf, .Yod],
    [.Ayin, .Yod, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Alef, .Het, .Tav],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Kaf, .Yod],
    [.He, .Yod, .Alef],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .He],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 66 ∧ verseTotal .Hebrew v0_214 = 2568 := ⟨rfl, rfl⟩

/-- Joshua 10:3 (Pym 83, 4266). -/
def v0_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Vav, .He, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Pe, .Resh, .Alef, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Pe, .Yod, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Dalet, .Bet, .Yod, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 83 ∧ verseTotal .Hebrew v0_215 = 4266 := ⟨rfl, rfl⟩

/-- Joshua 10:4 (Pym 49, 3325). -/
def v0_216 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Ayin, .Zayin, .Resh, .Nun, .Yod],
    [.Vav, .Nun, .Kaf, .He],
    [.Alef, .Tav],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.He, .Shin, .Lamed, .Yod, .Mem, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 49 ∧ verseTotal .Hebrew v0_216 = 3325 := ⟨rfl, rfl⟩

/-- Joshua 10:5 (Pym 97, 4646). -/
def v0_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 97 ∧ verseTotal .Hebrew v0_217 = 4646 := ⟨rfl, rfl⟩

/-- Joshua 10:6 (Pym 112, 5253). -/
def v0_218 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Nun, .Shin, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Resh, .PeFinal],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Mem, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Ayin, .Lamed, .He],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Mem, .He, .Resh, .He],
    [.Vav, .He, .Vav, .Shin, .Yod, .Ayin, .He],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Ayin, .Zayin, .Resh, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Qof, .Bet, .Tsadi, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .He, .Resh]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 112 ∧ verseTotal .Hebrew v0_218 = 5253 := ⟨rfl, rfl⟩

/-- Joshua 10:7 (Pym 45, 1420). -/
def v0_219 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.He, .Vav, .Alef],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Mem, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 45 ∧ verseTotal .Hebrew v0_219 = 1420 := ⟨rfl, rfl⟩

/-- Joshua 10:8 (Pym 53, 3111). -/
def v0_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Mem, .He, .MemFinal],
    [.Bet, .Pe, .Nun, .Yod, .KafFinal]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 53 ∧ verseTotal .Hebrew v0_220 = 3111 := ⟨rfl, rfl⟩

/-- Joshua 10:9 (Pym 35, 1413). -/
def v0_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 35 ∧ verseTotal .Hebrew v0_221 = 1413 := ⟨rfl, rfl⟩

/-- Joshua 10:10 (Pym 73, 3106). -/
def v0_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Mem, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .MemFinal],
    [.Dalet, .Resh, .KafFinal],
    [.Mem, .Ayin, .Lamed, .He],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Zayin, .Qof, .He],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Qof, .Dalet, .He]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 73 ∧ verseTotal .Hebrew v0_222 = 3106 := ⟨rfl, rfl⟩

/-- Joshua 10:11 (Pym 113, 7223). -/
def v0_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Nun, .Samekh, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .MemFinal],
    [.Bet, .Mem, .Vav, .Resh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Het, .Vav, .Resh, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Zayin, .Qof, .He],
    [.Vav, .Yod, .Mem, .Tav, .Vav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tav, .Vav],
    [.Bet, .Alef, .Bet, .Nun, .Yod],
    [.He, .Bet, .Resh, .Dalet],
    [.Mem, .Alef, .Shin, .Resh],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 113 ∧ verseTotal .Hebrew v0_223 = 7223 := ⟨rfl, rfl⟩

/-- Joshua 10:12 (Pym 85, 5309). -/
def v0_224 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tav, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Shin, .Mem, .Shin],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Dalet, .Vav, .MemFinal],
    [.Vav, .Yod, .Resh, .Het],
    [.Bet, .Ayin, .Mem, .Qof],
    [.Alef, .Yod, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 85 ∧ verseTotal .Hebrew v0_224 = 5309 := ⟨rfl, rfl⟩

/-- Joshua 10:13 (Pym 83, 4768). -/
def v0_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .MemFinal],
    [.He, .Shin, .Mem, .Shin],
    [.Vav, .Yod, .Resh, .Het],
    [.Ayin, .Mem, .Dalet],
    [.Ayin, .Dalet],
    [.Yod, .Qof, .MemFinal],
    [.Gimel, .Vav, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.He, .Lamed, .Alef],
    [.He, .Yod, .Alef],
    [.Kaf, .Tav, .Vav, .Bet, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.He, .Yod, .Shin, .Resh],
    [.Vav, .Yod, .Ayin, .Mem, .Dalet],
    [.He, .Shin, .Mem, .Shin],
    [.Bet, .Het, .Tsadi, .Yod],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .TsadiFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 83 ∧ verseTotal .Hebrew v0_225 = 4768 := ⟨rfl, rfl⟩

/-- Joshua 10:14 (Pym 56, 2227). -/
def v0_226 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Yod, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Vav],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 56 ∧ verseTotal .Hebrew v0_226 = 2227 := ⟨rfl, rfl⟩

/-- Joshua 10:15 (Pym 33, 1637). -/
def v0_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 33 ∧ verseTotal .Hebrew v0_227 = 1637 := ⟨rfl, rfl⟩

/-- Joshua 10:16 (Pym 35, 1567). -/
def v0_228 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Nun, .Samekh, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Het, .Bet, .Alef, .Vav],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Bet, .Mem, .Qof, .Dalet, .He]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 35 ∧ verseTotal .Hebrew v0_228 = 1567 := ⟨rfl, rfl⟩

/-- Joshua 10:17 (Pym 45, 2374). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Nun, .Het, .Bet, .Alef, .Yod, .MemFinal],
    [.Bet, .Mem, .Ayin, .Resh, .He],
    [.Bet, .Mem, .Qof, .Dalet, .He]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 45 ∧ verseTotal .Hebrew v0_229 = 2374 := ⟨rfl, rfl⟩

/-- Joshua 10:18 (Pym 53, 3011). -/
def v0_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Gimel, .Lamed, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Pe, .Yod],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .He, .Pe, .Qof, .Yod, .Dalet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Lamed, .Shin, .Mem, .Resh, .MemFinal]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 53 ∧ verseTotal .Hebrew v0_230 = 3011 := ⟨rfl, rfl⟩

/-- Joshua 10:19 (Pym 74, 4642). -/
def v0_231 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Mem, .Dalet, .Vav],
    [.Resh, .Dalet, .Pe, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Zayin, .Nun, .Bet, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Tav, .Nun, .Vav, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 74 ∧ verseTotal .Hebrew v0_231 = 4642 := ⟨rfl, rfl⟩

/-- Joshua 10:20 (Pym 75, 4563). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .He, .Kaf, .Vav, .Tav, .MemFinal],
    [.Mem, .Kaf, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Mem, .Alef, .Dalet],
    [.Ayin, .Dalet],
    [.Tav, .Mem, .MemFinal],
    [.Vav, .He, .Shin, .Resh, .Yod, .Dalet, .Yod, .MemFinal],
    [.Shin, .Resh, .Dalet, .Vav],
    [.Mem, .He, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 75 ∧ verseTotal .Hebrew v0_232 = 4563 := ⟨rfl, rfl⟩

/-- Joshua 10:21 (Pym 57, 3667). -/
def v0_233 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Qof, .Dalet, .He],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Alef],
    [.Het, .Resh, .TsadiFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Lamed, .Shin, .Nun, .Vav]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 57 ∧ verseTotal .Hebrew v0_233 = 3667 := ⟨rfl, rfl⟩

/-- Joshua 10:22 (Pym 56, 3863). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Pe, .Tav, .Het, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Vav, .He, .Vav, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .He]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 56 ∧ verseTotal .Hebrew v0_234 = 3863 := ⟨rfl, rfl⟩

/-- Joshua 10:23 (Pym 90, 6859). -/
def v0_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin, .Vav],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Tsadi, .Yod, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.Het, .Mem, .Shin, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 90 ∧ verseTotal .Hebrew v0_235 = 6859 := ⟨rfl, rfl⟩

/-- Joshua 10:24 (Pym 145, 8162). -/
def v0_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .He, .Vav, .Tsadi, .Yod, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Qof, .Tsadi, .Yod, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .He, .Lamed, .Kaf, .Vav, .Alef],
    [.Alef, .Tav, .Vav],
    [.Qof, .Resh, .Bet, .Vav],
    [.Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Resh, .Bet, .Vav],
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Tsadi, .Vav, .Alef, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 145 ∧ verseTotal .Hebrew v0_236 = 8162 := ⟨rfl, rfl⟩

/-- Joshua 10:25 (Pym 76, 4713). -/
def v0_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav, .Vav],
    [.Het, .Zayin, .Qof, .Vav],
    [.Vav, .Alef, .Mem, .Tsadi, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Yod, .Bet, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 76 ∧ verseTotal .Hebrew v0_237 = 4713 := ⟨rfl, rfl⟩

/-- Joshua 10:26 (Pym 59, 3600). -/
def v0_238 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .MemFinal],
    [.Vav, .Yod, .Tav, .Lamed, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Mem, .Shin, .He],
    [.Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Tav, .Lamed, .Vav, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Ayin, .Resh, .Bet]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 59 ∧ verseTotal .Hebrew v0_238 = 3600 := ⟨rfl, rfl⟩

/-- Joshua 10:27 (Pym 96, 5743). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Ayin, .Tav],
    [.Bet, .Vav, .Alef],
    [.He, .Shin, .Mem, .Shin],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Resh, .Yod, .Dalet, .Vav, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Bet, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Vav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Pe, .Yod],
    [.He, .Mem, .Ayin, .Resh, .He],
    [.Ayin, .Dalet],
    [.Ayin, .Tsadi, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 96 ∧ verseTotal .Hebrew v0_239 = 5743 := ⟨rfl, rfl⟩

/-- Joshua 10:28 (Pym 101, 7015). -/
def v0_240 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Qof, .Dalet, .He],
    [.Lamed, .Kaf, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Kaf, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.He, .Het, .Resh, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Mem, .Qof, .Dalet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 101 ∧ verseTotal .Hebrew v0_240 = 7015 := ⟨rfl, rfl⟩

/-- Joshua 10:29 (Pym 41, 1959). -/
def v0_241 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Mem, .Qof, .Dalet, .He],
    [.Lamed, .Bet, .Nun, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Nun, .He]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 41 ∧ verseTotal .Hebrew v0_241 = 1959 := ⟨rfl, rfl⟩

/-- Joshua 10:30 (Pym 91, 6606). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Gimel, .MemFinal],
    [.Alef, .Vav, .Tav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Yod, .Kaf, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Bet, .He],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 91 ∧ verseTotal .Hebrew v0_242 = 6606 := ⟨rfl, rfl⟩

/-- Joshua 10:31 (Pym 46, 2174). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Lamed, .Bet, .Nun, .He],
    [.Lamed, .Kaf, .Yod, .Shin, .He],
    [.Vav, .Yod, .Het, .NunFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Bet, .He]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 46 ∧ verseTotal .Hebrew v0_243 = 2174 := ⟨rfl, rfl⟩

/-- Joshua 10:32 (Pym 74, 5142). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Vav, .Yod, .Kaf, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Lamed, .Bet, .Nun, .He]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 74 ∧ verseTotal .Hebrew v0_244 = 5142 := ⟨rfl, rfl⟩

/-- Joshua 10:33 (Pym 57, 4269). -/
def v0_245 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Ayin, .Lamed, .He],
    [.He, .Resh, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Zayin, .Resh],
    [.Lamed, .Ayin, .Zayin, .Resh],
    [.Alef, .Tav],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Yod, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .Vav],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 57 ∧ verseTotal .Hebrew v0_245 = 4269 := ⟨rfl, rfl⟩

/-- Joshua 10:34 (Pym 50, 2360). -/
def v0_246 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .Shin],
    [.Ayin, .Gimel, .Lamed, .Nun, .He],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 50 ∧ verseTotal .Hebrew v0_246 = 2360 := ⟨rfl, rfl⟩

/-- Joshua 10:35 (Pym 67, 3607). -/
def v0_247 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Vav, .Yod, .Kaf, .Vav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Lamed, .Kaf, .Yod, .Shin]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 67 ∧ verseTotal .Hebrew v0_247 = 3607 := ⟨rfl, rfl⟩

/-- Joshua 10:36 (Pym 43, 1910). -/
def v0_248 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Mem, .Ayin, .Gimel, .Lamed, .Vav, .Nun, .He],
    [.Het, .Bet, .Resh, .Vav, .Nun, .He],
    [.Vav, .Yod, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 43 ∧ verseTotal .Hebrew v0_248 = 1910 := ⟨rfl, rfl⟩

/-- Joshua 10:37 (Pym 97, 7374). -/
def v0_249 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .Vav, .He],
    [.Vav, .Yod, .Kaf, .Vav, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Het, .Resh, .MemFinal],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 97 ∧ verseTotal .Hebrew v0_249 = 7374 := ⟨rfl, rfl⟩

/-- Joshua 10:38 (Pym 33, 1842). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Dalet, .Bet, .Resh, .He],
    [.Vav, .Yod, .Lamed, .Het, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 33 ∧ verseTotal .Hebrew v0_250 = 1842 := ⟨rfl, rfl⟩

/-- Joshua 10:39 (Pym 111, 7620). -/
def v0_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Yod, .Het, .Resh, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Lamed, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He],
    [.Vav, .Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Lamed, .Bet, .Nun, .He],
    [.Vav, .Lamed, .Mem, .Lamed, .Kaf, .He]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 111 ∧ verseTotal .Hebrew v0_251 = 7620 := ⟨rfl, rfl⟩

/-- Joshua 10:40 (Pym 95, 6621). -/
def v0_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .He, .Resh],
    [.Vav, .He, .Nun, .Gimel, .Bet],
    [.Vav, .He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .He, .Alef, .Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Mem, .He],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 95 ∧ verseTotal .Hebrew v0_252 = 6621 := ⟨rfl, rfl⟩

/-- Joshua 10:41 (Pym 42, 2707). -/
def v0_253 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Vav, .Ayin, .Dalet],
    [.Ayin, .Zayin, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Gimel, .Shin, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 42 ∧ verseTotal .Hebrew v0_253 = 2707 := ⟨rfl, rfl⟩

/-- Joshua 10:42 (Pym 61, 3767). -/
def v0_254 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Lamed, .Kaf, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Pe, .Ayin, .MemFinal],
    [.Alef, .Het, .Tav],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Nun, .Lamed, .Het, .MemFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 61 ∧ verseTotal .Hebrew v0_254 = 3767 := ⟨rfl, rfl⟩

/-- Joshua 10:43 (Pym 33, 1637). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Mem, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Het, .Nun, .He],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 33 ∧ verseTotal .Hebrew v0_255 = 1637 := ⟨rfl, rfl⟩

/-- Joshua 11:1 (Pym 58, 2773). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Bet, .Bet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Kaf, .Shin, .PeFinal]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 58 ∧ verseTotal .Hebrew v0_256 = 2773 := ⟨rfl, rfl⟩

/-- Joshua 11:2 (Pym 52, 3439). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Bet, .He, .Resh],
    [.Vav, .Bet, .Ayin, .Resh, .Bet, .He],
    [.Nun, .Gimel, .Bet],
    [.Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Nun, .Pe, .Vav, .Tav],
    [.Dalet, .Vav, .Resh],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 52 ∧ verseTotal .Hebrew v0_257 = 3439 := ⟨rfl, rfl⟩

/-- Joshua 11:3 (Pym 64, 3561). -/
def v0_258 : VerseOf .Hebrew := [
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Mem, .Mem, .Zayin, .Resh, .Het],
    [.Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Het, .Tav, .Yod],
    [.Vav, .He, .Pe, .Resh, .Zayin, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Bet, .He, .Resh],
    [.Vav, .He, .Het, .Vav, .Yod],
    [.Tav, .Het, .Tav],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 64 ∧ verseTotal .Hebrew v0_258 = 3561 := ⟨rfl, rfl⟩

/-- Joshua 11:4 (Pym 54, 3168). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.He, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Het, .Nun, .Yod, .He, .MemFinal],
    [.Ayin, .Mem, .MemFinal],
    [.Ayin, .MemFinal],
    [.Resh, .Bet],
    [.Kaf, .Het, .Vav, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.He, .Yod, .MemFinal],
    [.Lamed, .Resh, .Bet],
    [.Vav, .Samekh, .Vav, .Samekh],
    [.Vav, .Resh, .Kaf, .Bet],
    [.Resh, .Bet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 54 ∧ verseTotal .Hebrew v0_259 = 3168 := ⟨rfl, rfl⟩

/-- Joshua 11:5 (Pym 52, 1602). -/
def v0_260 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Ayin, .Dalet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Het, .Nun, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 52 ∧ verseTotal .Hebrew v0_260 = 1602 := ⟨rfl, rfl⟩

/-- Joshua 11:6 (Pym 96, 8413). -/
def v0_261 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Het, .Resh],
    [.Kaf, .Ayin, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed, .MemFinal],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .He, .MemFinal],
    [.Tav, .Ayin, .Qof, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Tav, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 96 ∧ verseTotal .Hebrew v0_261 = 8413 := ⟨rfl, rfl⟩

/-- Joshua 11:7 (Pym 48, 2111). -/
def v0_262 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Vav, .Yod, .Pe, .Lamed, .Vav],
    [.Bet, .He, .MemFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 48 ∧ verseTotal .Hebrew v0_262 = 2111 := ⟨rfl, rfl⟩

/-- Joshua 11:8 (Pym 89, 5978). -/
def v0_263 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .Nun, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Kaf, .Vav, .MemFinal],
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Resh, .Bet, .He],
    [.Vav, .Ayin, .Dalet],
    [.Mem, .Shin, .Resh, .Pe, .Vav, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Qof, .Ayin, .Tav],
    [.Mem, .Tsadi, .Pe, .He],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Resh, .Yod, .Dalet]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 89 ∧ verseTotal .Hebrew v0_263 = 5978 := ⟨rfl, rfl⟩

/-- Joshua 11:9 (Pym 53, 4635). -/
def v0_264 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Lamed, .He, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Samekh, .Vav, .Samekh, .Yod, .He, .MemFinal],
    [.Ayin, .Qof, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Resh, .Kaf, .Bet, .Tav, .Yod, .He, .MemFinal],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 53 ∧ verseTotal .Hebrew v0_264 = 4635 := ⟨rfl, rfl⟩

/-- Joshua 11:10 (Pym 71, 4414). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Mem, .Lamed, .Kaf, .He],
    [.He, .Kaf, .He],
    [.Bet, .Het, .Resh, .Bet],
    [.Kaf, .Yod],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.He, .Yod, .Alef],
    [.Resh, .Alef, .Shin],
    [.Kaf, .Lamed],
    [.He, .Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 71 ∧ verseTotal .Hebrew v0_265 = 4414 := ⟨rfl, rfl⟩

/-- Joshua 11:11 (Pym 52, 4745). -/
def v0_266 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .He],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Het, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Mem, .He],
    [.Vav, .Alef, .Tav],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 52 ∧ verseTotal .Hebrew v0_266 = 4745 := ⟨rfl, rfl⟩

/-- Joshua 11:12 (Pym 73, 4155). -/
def v0_267 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Dalet],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 73 ∧ verseTotal .Hebrew v0_267 = 4155 := ⟨rfl, rfl⟩

/-- Joshua 11:13 (Pym 54, 5132). -/
def v0_268 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Tav, .Lamed, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Resh, .Pe, .MemFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Zayin, .Vav, .Lamed, .Tav, .Yod],
    [.Alef, .Tav],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Lamed, .Bet, .Dalet, .He],
    [.Shin, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 54 ∧ verseTotal .Hebrew v0_268 = 5132 := ⟨rfl, rfl⟩

/-- Joshua 11:14 (Pym 80, 4615). -/
def v0_269 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Lamed, .Lamed],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .He, .Bet, .He, .Mem, .He],
    [.Bet, .Zayin, .Zayin, .Vav],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Kaf, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Ayin, .Dalet],
    [.He, .Shin, .Mem, .Dalet, .MemFinal],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Shin, .Alef, .Yod, .Resh, .Vav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Mem, .He]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 80 ∧ verseTotal .Hebrew v0_269 = 4615 := ⟨rfl, rfl⟩

/-- Joshua 11:15 (Pym 73, 5602). -/
def v0_270 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Kaf, .NunFinal],
    [.Tsadi, .Vav, .He],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Alef],
    [.He, .Samekh, .Yod, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 73 ∧ verseTotal .Hebrew v0_270 = 5602 := ⟨rfl, rfl⟩

/-- Joshua 11:16 (Pym 77, 6998). -/
def v0_271 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .He, .Resh],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Shin, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Shin, .Pe, .Lamed, .Tav, .He]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 77 ∧ verseTotal .Hebrew v0_271 = 6998 := ⟨rfl, rfl⟩

/-- Joshua 11:17 (Pym 71, 4600). -/
def v0_272 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.He, .Het, .Lamed, .Qof],
    [.He, .Ayin, .Vav, .Lamed, .He],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .Ayin, .Lamed],
    [.Gimel, .Dalet],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Tav, .Het, .Tav],
    [.He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Lamed, .Kaf, .Dalet],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Yod, .Mem, .Yod, .Tav, .MemFinal]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 71 ∧ verseTotal .Hebrew v0_272 = 4600 := ⟨rfl, rfl⟩

/-- Joshua 11:18 (Pym 35, 1878). -/
def v0_273 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 35 ∧ verseTotal .Hebrew v0_273 = 1878 := ⟨rfl, rfl⟩

/-- Joshua 11:19 (Pym 60, 3905). -/
def v0_274 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.He, .Yod, .Tav, .He],
    [.Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Lamed, .Tav, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Yod, .Shin, .Bet, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Lamed],
    [.Lamed, .Qof, .Het, .Vav],
    [.Bet, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 60 ∧ verseTotal .Hebrew v0_274 = 3905 := ⟨rfl, rfl⟩

/-- Joshua 11:20 (Pym 94, 7273). -/
def v0_275 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Het, .Zayin, .Qof],
    [.Alef, .Tav],
    [.Lamed, .Bet, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef, .Tav],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Tav, .Het, .Nun, .He],
    [.Kaf, .Yod],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 94 ∧ verseTotal .Hebrew v0_275 = 7273 := ⟨rfl, rfl⟩

/-- Joshua 11:21 (Pym 91, 5681). -/
def v0_276 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Vav, .Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Tav],
    [.He, .Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .He, .Resh],
    [.Mem, .NunFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Mem, .NunFinal],
    [.Ayin, .Nun, .Bet],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Resh],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Mem, .Kaf, .Lamed],
    [.He, .Resh],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .MemFinal],
    [.Ayin, .Resh, .Yod, .He, .MemFinal],
    [.He, .Het, .Resh, .Yod, .Mem, .MemFinal],
    [.Yod, .He, .Vav, .Shin, .Ayin]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 91 ∧ verseTotal .Hebrew v0_276 = 5681 := ⟨rfl, rfl⟩

/-- Joshua 11:22 (Pym 44, 3522). -/
def v0_277 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Nun, .Vav, .Tav, .Resh],
    [.Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.Bet, .Ayin, .Zayin, .He],
    [.Bet, .Gimel, .Tav],
    [.Vav, .Bet, .Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Nun, .Shin, .Alef, .Resh, .Vav]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 44 ∧ verseTotal .Hebrew v0_277 = 3522 := ⟨rfl, rfl⟩

/-- Joshua 11:23 (Pym 85, 5910). -/
def v0_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Mem, .Het, .Lamed, .Qof, .Tav, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tet, .Yod, .He, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Qof, .Tet, .He],
    [.Mem, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 85 ∧ verseTotal .Hebrew v0_278 = 5910 := ⟨rfl, rfl⟩

/-- Joshua 12:1 (Pym 86, 5891). -/
def v0_279 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav],
    [.Alef, .Resh, .Tsadi, .MemFinal],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.He, .Shin, .Mem, .Shin],
    [.Mem, .Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 86 ∧ verseTotal .Hebrew v0_279 = 5891 := ⟨rfl, rfl⟩

/-- Joshua 12:2 (Pym 87, 5208). -/
def v0_280 : VerseOf .Hebrew := [
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Mem, .Shin, .Lamed],
    [.Mem, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .Tav, .Vav, .KafFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .Bet, .Qof],
    [.He, .Nun, .Het, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 87 ∧ verseTotal .Hebrew v0_280 = 5208 := ⟨rfl, rfl⟩

/-- Joshua 12:3 (Pym 72, 5768). -/
def v0_281 : VerseOf .Hebrew := [
    [.Vav, .He, .Ayin, .Resh, .Bet, .He],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Kaf, .Nun, .Resh, .Vav, .Tav],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Vav, .Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Dalet, .Resh, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.He, .Yod, .Shin, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Tav, .Yod, .Mem, .NunFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Shin, .Dalet, .Vav, .Tav],
    [.He, .Pe, .Samekh, .Gimel, .He]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 72 ∧ verseTotal .Hebrew v0_281 = 5768 := ⟨rfl, rfl⟩

/-- Joshua 12:4 (Pym 44, 3553). -/
def v0_282 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Mem, .Yod, .Tav, .Resh],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.He, .Yod, .Vav, .Shin, .Bet],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .Dalet, .Resh, .Ayin, .Yod]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 44 ∧ verseTotal .Hebrew v0_282 = 3553 := ⟨rfl, rfl⟩

/-- Joshua 12:5 (Pym 71, 3472). -/
def v0_283 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Lamed],
    [.Bet, .He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Samekh, .Lamed, .Kaf, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 71 ∧ verseTotal .Hebrew v0_283 = 3472 := ⟨rfl, rfl⟩

/-- Joshua 12:6 (Pym 67, 3767). -/
def v0_284 : VerseOf .Hebrew := [
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Kaf, .Vav, .MemFinal],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Resh, .Shin, .He],
    [.Lamed, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .Lamed, .Gimel, .Dalet, .Yod],
    [.Vav, .Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 67 ∧ verseTotal .Hebrew v0_284 = 3767 := ⟨rfl, rfl⟩

/-- Joshua 12:7 (Pym 111, 7468). -/
def v0_285 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Mem, .He],
    [.Mem, .Bet, .Ayin, .Lamed],
    [.Gimel, .Dalet],
    [.Bet, .Bet, .Qof, .Ayin, .Tav],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.He, .He, .Resh],
    [.He, .Het, .Lamed, .Qof],
    [.He, .Ayin, .Lamed, .He],
    [.Shin, .Ayin, .Yod, .Resh, .He],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Lamed, .Shin, .Bet, .Tet, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Resh, .Shin, .He],
    [.Kaf, .Mem, .Het, .Lamed, .Qof, .Tav, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 111 ∧ verseTotal .Hebrew v0_285 = 7468 := ⟨rfl, rfl⟩

/-- Joshua 12:8 (Pym 65, 3271). -/
def v0_286 : VerseOf .Hebrew := [
    [.Bet, .He, .Resh],
    [.Vav, .Bet, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Bet, .Alef, .Shin, .Dalet, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Nun, .Gimel, .Bet],
    [.He, .Het, .Tav, .Yod],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Vav, .He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.He, .Pe, .Resh, .Zayin, .Yod],
    [.He, .Het, .Vav, .Yod],
    [.Vav, .He, .Yod, .Bet, .Vav, .Samekh, .Yod]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 65 ∧ verseTotal .Hebrew v0_286 = 3271 := ⟨rfl, rfl⟩

/-- Joshua 12:9 (Pym 31, 1603). -/
def v0_287 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Ayin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Tsadi, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 31 ∧ verseTotal .Hebrew v0_287 = 1603 := ⟨rfl, rfl⟩

/-- Joshua 12:10 (Pym 23, 1058). -/
def v0_288 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 23 ∧ verseTotal .Hebrew v0_288 = 1058 := ⟨rfl, rfl⟩

/-- Joshua 12:11 (Pym 21, 1222). -/
def v0_289 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 21 ∧ verseTotal .Hebrew v0_289 = 1222 := ⟨rfl, rfl⟩

/-- Joshua 12:12 (Pym 20, 575). -/
def v0_290 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Gimel, .Lamed, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Zayin, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 20 ∧ verseTotal .Hebrew v0_290 = 575 := ⟨rfl, rfl⟩

/-- Joshua 12:13 (Pym 18, 619). -/
def v0_291 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Dalet, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 18 ∧ verseTotal .Hebrew v0_291 = 619 := ⟨rfl, rfl⟩

/-- Joshua 12:14 (Pym 19, 733). -/
def v0_292 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Resh, .Mem, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Resh, .Dalet],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 19 ∧ verseTotal .Hebrew v0_292 = 733 := ⟨rfl, rfl⟩

/-- Joshua 12:15 (Pym 20, 437). -/
def v0_293 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Nun, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Dalet, .Lamed, .MemFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 20 ∧ verseTotal .Hebrew v0_293 = 437 := ⟨rfl, rfl⟩

/-- Joshua 12:16 (Pym 21, 798). -/
def v0_294 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Qof, .Dalet, .He],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 21 ∧ verseTotal .Hebrew v0_294 = 798 := ⟨rfl, rfl⟩

/-- Joshua 12:17 (Pym 19, 988). -/
def v0_295 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Pe, .Vav, .Het],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Pe, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 19 ∧ verseTotal .Hebrew v0_295 = 988 := ⟨rfl, rfl⟩

/-- Joshua 12:18 (Pym 20, 973). -/
def v0_296 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Pe, .Qof],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Lamed, .Shin, .Resh, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 20 ∧ verseTotal .Hebrew v0_296 = 973 := ⟨rfl, rfl⟩

/-- Joshua 12:19 (Pym 20, 610). -/
def v0_297 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Dalet, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Tsadi, .Vav, .Resh],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 20 ∧ verseTotal .Hebrew v0_297 = 610 := ⟨rfl, rfl⟩

/-- Joshua 12:20 (Pym 26, 1500). -/
def v0_298 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Mem, .Resh, .Alef, .Vav, .NunFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Kaf, .Shin, .PeFinal],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 26 ∧ verseTotal .Hebrew v0_298 = 1500 := ⟨rfl, rfl⟩

/-- Joshua 12:21 (Pym 20, 799). -/
def v0_299 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Ayin, .Nun, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Gimel, .Dalet, .Vav],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 20 ∧ verseTotal .Hebrew v0_299 = 799 := ⟨rfl, rfl⟩

/-- Joshua 12:22 (Pym 25, 1200). -/
def v0_300 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Qof, .Dalet, .Shin],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Qof, .Nun, .Ayin, .MemFinal],
    [.Lamed, .Kaf, .Resh, .Mem, .Lamed],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 25 ∧ verseTotal .Hebrew v0_300 = 1200 := ⟨rfl, rfl⟩

/-- Joshua 12:23 (Pym 31, 1341). -/
def v0_301 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Dalet, .Vav, .Resh],
    [.Lamed, .Nun, .Pe, .Tav],
    [.Dalet, .Vav, .Resh],
    [.Alef, .Het, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 31 ∧ verseTotal .Hebrew v0_301 = 1341 := ⟨rfl, rfl⟩

/-- Joshua 12:24 (Pym 26, 1687). -/
def v0_302 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .KafFinal],
    [.Tav, .Resh, .Tsadi, .He],
    [.Alef, .Het, .Dalet],
    [.Kaf, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Het, .Dalet]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 26 ∧ verseTotal .Hebrew v0_302 = 1687 := ⟨rfl, rfl⟩

/-- Joshua 13:1 (Pym 67, 4512). -/
def v0_303 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Zayin, .Qof, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Tav, .He],
    [.Zayin, .Qof, .Nun, .Tav, .He],
    [.Bet, .Alef, .Tav],
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Nun, .Shin, .Alef, .Resh, .He],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Lamed, .Resh, .Shin, .Tav, .He]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 67 ∧ verseTotal .Hebrew v0_303 = 4512 := ⟨rfl, rfl⟩

/-- Joshua 13:2 (Pym 37, 3634). -/
def v0_304 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Tav],
    [.Kaf, .Lamed],
    [.Gimel, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.He, .Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 37 ∧ verseTotal .Hebrew v0_304 = 3634 := ⟨rfl, rfl⟩

/-- Joshua 13:3 (Pym 101, 7718). -/
def v0_305 : VerseOf .Hebrew := [
    [.Mem, .NunFinal],
    [.He, .Shin, .Yod, .Het, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Lamed, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Tav, .Het, .Shin, .Bet],
    [.Het, .Mem, .Shin, .Tav],
    [.Samekh, .Resh, .Nun, .Yod],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.He, .Ayin, .Zayin, .Tav, .Yod],
    [.Vav, .He, .Alef, .Shin, .Dalet, .Vav, .Dalet, .Yod],
    [.He, .Alef, .Shin, .Qof, .Lamed, .Vav, .Nun, .Yod],
    [.He, .Gimel, .Tav, .Yod],
    [.Vav, .He, .Ayin, .Qof, .Resh, .Vav, .Nun, .Yod],
    [.Vav, .He, .Ayin, .Vav, .Yod, .MemFinal]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 101 ∧ verseTotal .Hebrew v0_305 = 7718 := ⟨rfl, rfl⟩

/-- Joshua 13:4 (Pym 48, 2773). -/
def v0_306 : VerseOf .Hebrew := [
    [.Mem, .Tav, .Yod, .Mem, .NunFinal],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Kaf, .Nun, .Ayin, .Nun, .Yod],
    [.Vav, .Mem, .Ayin, .Resh, .He],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Alef, .Pe, .Qof, .He],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.He, .Alef, .Mem, .Resh, .Yod]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 48 ∧ verseTotal .Hebrew v0_306 = 2773 := ⟨rfl, rfl⟩

/-- Joshua 13:5 (Pym 52, 3478). -/
def v0_307 : VerseOf .Hebrew := [
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.He, .Gimel, .Bet, .Lamed, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het],
    [.He, .Shin, .Mem, .Shin],
    [.Mem, .Bet, .Ayin, .Lamed],
    [.Gimel, .Dalet],
    [.Tav, .Het, .Tav],
    [.He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Het, .Mem, .Tav]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 52 ∧ verseTotal .Hebrew v0_307 = 3478 := ⟨rfl, rfl⟩

/-- Joshua 13:6 (Pym 84, 5817). -/
def v0_308 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .He, .Resh],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Bet, .Nun, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Mem, .Shin, .Resh, .Pe, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.Tsadi, .Yod, .Dalet, .Nun, .Yod, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Vav, .Resh, .Yod, .Shin, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Resh, .Qof],
    [.He, .Pe, .Lamed, .He],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .KafFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 84 ∧ verseTotal .Hebrew v0_308 = 5817 := ⟨rfl, rfl⟩

/-- Joshua 13:7 (Pym 46, 4220). -/
def v0_309 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Het, .Lamed, .Qof],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Nun, .Het, .Lamed, .He],
    [.Lamed, .Tav, .Shin, .Ayin, .Tav],
    [.He, .Shin, .Bet, .Tet, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Shin, .Bet, .Tet],
    [.He, .Mem, .Nun, .Shin, .He]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 46 ∧ verseTotal .Hebrew v0_309 = 4220 := ⟨rfl, rfl⟩

/-- Joshua 13:8 (Pym 70, 4857). -/
def v0_310 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav],
    [.He, .Resh, .Alef, .Vav, .Bet, .Nun, .Yod],
    [.Vav, .He, .Gimel, .Dalet, .Yod],
    [.Lamed, .Qof, .Het, .Vav],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 70 ∧ verseTotal .Hebrew v0_310 = 4857 := ⟨rfl, rfl⟩

/-- Joshua 13:9 (Pym 58, 4489). -/
def v0_311 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Mem, .Yod, .Dalet, .Bet, .Alef],
    [.Ayin, .Dalet],
    [.Dalet, .Yod, .Bet, .Vav, .NunFinal]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 58 ∧ verseTotal .Hebrew v0_311 = 4489 := ⟨rfl, rfl⟩

/-- Joshua 13:10 (Pym 44, 2118). -/
def v0_312 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 44 ∧ verseTotal .Hebrew v0_312 = 2118 := ⟨rfl, rfl⟩

/-- Joshua 13:11 (Pym 47, 2407). -/
def v0_313 : VerseOf .Hebrew := [
    [.Vav, .He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.Vav, .Kaf, .Lamed],
    [.He, .Resh],
    [.Het, .Resh, .Mem, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.Ayin, .Dalet],
    [.Samekh, .Lamed, .Kaf, .He]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 47 ∧ verseTotal .Hebrew v0_313 = 2407 := ⟨rfl, rfl⟩

/-- Joshua 13:12 (Pym 64, 5807). -/
def v0_314 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Bet, .Alef, .Dalet, .Resh, .Ayin, .Yod],
    [.He, .Vav, .Alef],
    [.Nun, .Shin, .Alef, .Resh],
    [.Mem, .Yod, .Tav, .Resh],
    [.He, .Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Shin, .He],
    [.Vav, .Yod, .Resh, .Shin, .MemFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 64 ∧ verseTotal .Hebrew v0_314 = 5807 := ⟨rfl, rfl⟩

/-- Joshua 13:13 (Pym 65, 5404). -/
def v0_315 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Resh, .Yod, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.He, .Gimel, .Shin, .Vav, .Resh, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.Vav, .Yod, .Shin, .Bet],
    [.Gimel, .Shin, .Vav, .Resh],
    [.Vav, .Mem, .Ayin, .Kaf, .Tav],
    [.Bet, .Qof, .Resh, .Bet],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 65 ∧ verseTotal .Hebrew v0_315 = 5404 := ⟨rfl, rfl⟩

/-- Joshua 13:14 (Pym 52, 3509). -/
def v0_316 : VerseOf .Hebrew := [
    [.Resh, .Qof],
    [.Lamed, .Shin, .Bet, .Tet],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Alef, .Shin, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Lamed, .Tav, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Vav]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 52 ∧ verseTotal .Hebrew v0_316 = 3509 := ⟨rfl, rfl⟩

/-- Joshua 13:15 (Pym 26, 2114). -/
def v0_317 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 26 ∧ verseTotal .Hebrew v0_317 = 2114 := ⟨rfl, rfl⟩

/-- Joshua 13:16 (Pym 65, 4595). -/
def v0_318 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Shin, .Pe, .Tav],
    [.Nun, .Het, .Lamed],
    [.Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Nun, .Het, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Mem, .Yod, .Dalet, .Bet, .Alef]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 65 ∧ verseTotal .Hebrew v0_318 = 4595 := ⟨rfl, rfl⟩

/-- Joshua 13:17 (Pym 44, 3074). -/
def v0_319 : VerseOf .Hebrew := [
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Yod, .Shin, .Resh],
    [.Dalet, .Yod, .Bet, .Vav, .NunFinal],
    [.Vav, .Bet, .Mem, .Vav, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Vav, .Bet, .Yod, .Tav],
    [.Bet, .Ayin, .Lamed],
    [.Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 44 ∧ verseTotal .Hebrew v0_319 = 3074 := ⟨rfl, rfl⟩

/-- Joshua 13:18 (Pym 15, 1262). -/
def v0_320 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Tsadi, .He],
    [.Vav, .Qof, .Dalet, .Mem, .Tav],
    [.Vav, .Mem, .Pe, .Ayin, .Tav]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 15 ∧ verseTotal .Hebrew v0_320 = 1262 := ⟨rfl, rfl⟩

/-- Joshua 13:19 (Pym 27, 2750). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Mem, .He],
    [.Vav, .Tsadi, .Resh, .Tav],
    [.He, .Shin, .Het, .Resh],
    [.Bet, .He, .Resh],
    [.He, .Ayin, .Mem, .Qof]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 27 ∧ verseTotal .Hebrew v0_321 = 2750 := ⟨rfl, rfl⟩

/-- Joshua 13:20 (Pym 29, 2823). -/
def v0_322 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Pe, .Ayin, .Vav, .Resh],
    [.Vav, .Alef, .Shin, .Dalet, .Vav, .Tav],
    [.He, .Pe, .Samekh, .Gimel, .He],
    [.Vav, .Bet, .Yod, .Tav],
    [.He, .Yod, .Shin, .Mem, .Vav, .Tav]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 29 ∧ verseTotal .Hebrew v0_322 = 2823 := ⟨rfl, rfl⟩

/-- Joshua 13:21 (Pym 116, 9157). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Mem, .Shin, .He],
    [.Alef, .Tav, .Vav],
    [.Vav, .Alef, .Tav],
    [.Nun, .Shin, .Yod, .Alef, .Yod],
    [.Mem, .Dalet, .Yod, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .Vav, .Yod],
    [.Vav, .Alef, .Tav],
    [.Resh, .Qof, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Het, .Vav, .Resh],
    [.Vav, .Alef, .Tav],
    [.Resh, .Bet, .Ayin],
    [.Nun, .Samekh, .Yod, .Kaf, .Yod],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Yod, .Shin, .Bet, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 116 ∧ verseTotal .Hebrew v0_323 = 9157 := ⟨rfl, rfl⟩

/-- Joshua 13:22 (Pym 42, 2273). -/
def v0_324 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Lamed, .Ayin, .MemFinal],
    [.Bet, .NunFinal],
    [.Bet, .Ayin, .Vav, .Resh],
    [.He, .Qof, .Vav, .Samekh, .MemFinal],
    [.He, .Resh, .Gimel, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 42 ∧ verseTotal .Hebrew v0_324 = 2273 := ⟨rfl, rfl⟩

/-- Joshua 13:23 (Pym 60, 3518). -/
def v0_325 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 60 ∧ verseTotal .Hebrew v0_325 = 3518 := ⟨rfl, rfl⟩

/-- Joshua 13:24 (Pym 26, 1899). -/
def v0_326 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Mem, .Tet, .He],
    [.Gimel, .Dalet],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 26 ∧ verseTotal .Hebrew v0_326 = 1899 := ⟨rfl, rfl⟩

/-- Joshua 13:25 (Pym 59, 3088). -/
def v0_327 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Het, .Tsadi, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Resh, .Bet, .He]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 59 ∧ verseTotal .Hebrew v0_327 = 3088 := ⟨rfl, rfl⟩

/-- Joshua 13:26 (Pym 40, 2008). -/
def v0_328 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Resh, .Mem, .Tav],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Bet, .Tet, .Nun, .Yod, .MemFinal],
    [.Vav, .Mem, .Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Dalet, .Bet, .Resh]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 40 ∧ verseTotal .Hebrew v0_328 = 2008 := ⟨rfl, rfl⟩

/-- Joshua 13:27 (Pym 84, 6148). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Ayin, .Mem, .Qof],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .MemFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Nun, .Mem, .Resh, .He],
    [.Vav, .Samekh, .Kaf, .Vav, .Tav],
    [.Vav, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Yod, .Tav, .Resh],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Gimel, .Bet, .Lamed],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.Yod, .MemFinal],
    [.Kaf, .Nun, .Resh, .Tav],
    [.Ayin, .Bet, .Resh],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 84 ∧ verseTotal .Hebrew v0_329 = 6148 := ⟨rfl, rfl⟩

/-- Joshua 13:28 (Pym 31, 2547). -/
def v0_330 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Bet, .Nun, .Yod],
    [.Gimel, .Dalet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 31 ∧ verseTotal .Hebrew v0_330 = 2547 := ⟨rfl, rfl⟩

/-- Joshua 13:29 (Pym 44, 3239). -/
def v0_331 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Shin, .Bet, .Tet],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 44 ∧ verseTotal .Hebrew v0_331 = 3239 := ⟨rfl, rfl⟩

/-- Joshua 13:30 (Pym 63, 4295). -/
def v0_332 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Gimel, .Bet, .Vav, .Lamed, .MemFinal],
    [.Mem, .Mem, .Het, .Nun, .Yod, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Bet, .Shin, .NunFinal],
    [.Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Bet, .Shin, .NunFinal],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Vav, .Tav],
    [.Yod, .Alef, .Yod, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Shin, .Shin, .Yod, .MemFinal],
    [.Ayin, .Yod, .Resh]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 63 ∧ verseTotal .Hebrew v0_332 = 4295 := ⟨rfl, rfl⟩

/-- Joshua 13:31 (Pym 71, 5331). -/
def v0_333 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Ayin, .Shin, .Tav, .Resh, .Vav, .Tav],
    [.Vav, .Alef, .Dalet, .Resh, .Ayin, .Yod],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Ayin, .Vav, .Gimel],
    [.Bet, .Bet, .Shin, .NunFinal],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Nun, .Shin, .He],
    [.Lamed, .Het, .Tsadi, .Yod],
    [.Bet, .Nun, .Yod],
    [.Mem, .Kaf, .Yod, .Resh],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Vav, .Tav, .MemFinal]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 71 ∧ verseTotal .Hebrew v0_333 = 5331 := ⟨rfl, rfl⟩

/-- Joshua 13:32 (Pym 41, 2799). -/
def v0_334 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Lamed],
    [.Mem, .Shin, .He],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Yod, .Resh, .Yod, .Het, .Vav],
    [.Mem, .Zayin, .Resh, .Het, .He]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 41 ∧ verseTotal .Hebrew v0_334 = 2799 := ⟨rfl, rfl⟩

/-- Joshua 13:33 (Pym 52, 3322). -/
def v0_335 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Shin, .Bet, .Tet],
    [.He, .Lamed, .Vav, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Nun, .Het, .Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Alef],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .He, .MemFinal]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 52 ∧ verseTotal .Hebrew v0_335 = 3322 := ⟨rfl, rfl⟩

/-- Joshua 14:1 (Pym 81, 5727). -/
def v0_336 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Lamed, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Nun, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Het, .Lamed, .Vav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Alef, .Lamed, .Ayin, .Zayin, .Resh],
    [.He, .Kaf, .He, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .NunFinal],
    [.Nun, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .Shin, .Yod],
    [.Alef, .Bet, .Vav, .Tav],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Lamed, .Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 81 ∧ verseTotal .Hebrew v0_336 = 5727 := ⟨rfl, rfl⟩

/-- Joshua 14:2 (Pym 45, 3611). -/
def v0_337 : VerseOf .Hebrew := [
    [.Bet, .Gimel, .Vav, .Resh, .Lamed],
    [.Nun, .Het, .Lamed, .Tav, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Shin, .He],
    [.Lamed, .Tav, .Shin, .Ayin, .Tav],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Tet, .He]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 45 ∧ verseTotal .Hebrew v0_337 = 3611 := ⟨rfl, rfl⟩

/-- Joshua 14:3 (Pym 57, 4176). -/
def v0_338 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Shin, .He],
    [.Nun, .Het, .Lamed, .Tav],
    [.Shin, .Nun, .Yod],
    [.He, .Mem, .Tet, .Vav, .Tav],
    [.Vav, .Het, .Tsadi, .Yod],
    [.He, .Mem, .Tet, .He],
    [.Mem, .Ayin, .Bet, .Resh],
    [.Lamed, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Nun, .Het, .Lamed, .He],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 57 ∧ verseTotal .Hebrew v0_338 = 4176 := ⟨rfl, rfl⟩

/-- Joshua 14:4 (Pym 82, 5194). -/
def v0_339 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Vav, .Samekh, .PeFinal],
    [.Shin, .Nun, .Yod],
    [.Mem, .Tet, .Vav, .Tav],
    [.Mem, .Nun, .Shin, .He],
    [.Vav, .Alef, .Pe, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Het, .Lamed, .Qof],
    [.Lamed, .Lamed, .Vav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Vav, .Mem, .Gimel, .Resh, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Qof, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Qof, .Nun, .Yod, .Nun, .MemFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 82 ∧ verseTotal .Hebrew v0_339 = 5194 := ⟨rfl, rfl⟩

/-- Joshua 14:5 (Pym 41, 3300). -/
def v0_340 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Yod, .Het, .Lamed, .Qof, .Vav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 41 ∧ verseTotal .Hebrew v0_340 = 3300 := ⟨rfl, rfl⟩

/-- Joshua 14:6 (Pym 109, 6441). -/
def v0_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Bet, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.He, .Qof, .Nun, .Zayin, .Yod],
    [.Alef, .Tav, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Dalet, .Vav, .Tav, .Yod, .KafFinal],
    [.Bet, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 109 ∧ verseTotal .Hebrew v0_341 = 6441 := ⟨rfl, rfl⟩

/-- Joshua 14:7 (Pym 70, 5332). -/
def v0_342 : VerseOf .Hebrew := [
    [.Bet, .NunFinal],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Shin, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Bet, .Shin, .Lamed, .Het],
    [.Mem, .Shin, .He],
    [.Ayin, .Bet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Yod],
    [.Mem, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Lamed, .Resh, .Gimel, .Lamed],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Alef, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .MemFinal],
    [.Lamed, .Bet, .Bet, .Yod]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 70 ∧ verseTotal .Hebrew v0_342 = 5332 := ⟨rfl, rfl⟩

/-- Joshua 14:8 (Pym 47, 2280). -/
def v0_343 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Yod],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed, .Vav],
    [.Ayin, .Mem, .Yod],
    [.He, .Mem, .Samekh, .Yod, .Vav],
    [.Alef, .Tav],
    [.Lamed, .Bet],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Tav, .Yod],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 47 ∧ verseTotal .Hebrew v0_343 = 2280 := ⟨rfl, rfl⟩

/-- Joshua 14:9 (Pym 82, 4160). -/
def v0_344 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Mem, .Shin, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Kaf, .He],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Bet, .He],
    [.Lamed, .KafFinal],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .KafFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Alef, .Tav],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 82 ∧ verseTotal .Hebrew v0_344 = 4160 := ⟨rfl, rfl⟩

/-- Joshua 14:10 (Pym 111, 7303). -/
def v0_345 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.He, .Het, .Yod, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Zayin, .He],
    [.Alef, .Resh, .Bet, .Ayin, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Shin, .Nun, .He],
    [.Mem, .Alef, .Zayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Alef, .Nun, .Kaf, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Bet, .NunFinal],
    [.Het, .Mem, .Shin],
    [.Vav, .Shin, .Mem, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Nun, .He]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 111 ∧ verseTotal .Hebrew v0_345 = 7303 := ⟨rfl, rfl⟩

/-- Joshua 14:11 (Pym 60, 3325). -/
def v0_346 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet, .Nun, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Het, .Zayin, .Qof],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Vav, .Tav, .Yod],
    [.Mem, .Shin, .He],
    [.Kaf, .Kaf, .Het, .Yod],
    [.Alef, .Zayin],
    [.Vav, .Kaf, .Kaf, .Het, .Yod],
    [.Ayin, .Tav, .He],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Lamed, .Tsadi, .Alef, .Tav],
    [.Vav, .Lamed, .Bet, .Vav, .Alef]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 60 ∧ verseTotal .Hebrew v0_346 = 3325 := ⟨rfl, rfl⟩

/-- Joshua 14:12 (Pym 107, 8050). -/
def v0_347 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Alef, .Tav],
    [.He, .He, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Shin, .Mem, .Ayin, .Tav],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Yod],
    [.Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Vav, .Ayin, .Resh, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Vav, .He, .Vav, .Resh, .Shin, .Tav, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 107 ∧ verseTotal .Hebrew v0_347 = 8050 := ⟨rfl, rfl⟩

/-- Joshua 14:13 (Pym 38, 2175). -/
def v0_348 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Resh, .Kaf, .He, .Vav],
    [.Yod, .He, .Vav, .Shin, .Ayin],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Lamed, .Nun, .Het, .Lamed, .He]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 38 ∧ verseTotal .Hebrew v0_348 = 2175 := ⟨rfl, rfl⟩

/-- Joshua 14:14 (Pym 68, 3116). -/
def v0_349 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Yod, .Tav, .He],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.He, .Qof, .Nun, .Zayin, .Yod],
    [.Lamed, .Nun, .Het, .Lamed, .He],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 68 ∧ verseTotal .Hebrew v0_349 = 3116 := ⟨rfl, rfl⟩

/-- Joshua 14:15 (Pym 54, 3066). -/
def v0_350 : VerseOf .Hebrew := [
    [.Vav, .Shin, .MemFinal],
    [.Het, .Bet, .Resh, .Vav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.He, .Alef, .Dalet, .MemFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Ayin, .Nun, .Qof, .Yod, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Qof, .Tet, .He],
    [.Mem, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 54 ∧ verseTotal .Hebrew v0_350 = 3066 := ⟨rfl, rfl⟩

/-- Joshua 15:1 (Pym 56, 2653). -/
def v0_351 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Gimel, .Vav, .Resh, .Lamed],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Tsadi, .NunFinal],
    [.Nun, .Gimel, .Bet, .He],
    [.Mem, .Qof, .Tsadi, .He],
    [.Tav, .Yod, .Mem, .NunFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 56 ∧ verseTotal .Hebrew v0_351 = 2653 := ⟨rfl, rfl⟩

/-- Joshua 15:2 (Pym 38, 1245). -/
def v0_352 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet],
    [.Mem, .Qof, .Tsadi, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Mem, .NunFinal],
    [.He, .Lamed, .Shin, .NunFinal],
    [.He, .Pe, .Nun, .He],
    [.Nun, .Gimel, .Bet, .He]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 38 ∧ verseTotal .Hebrew v0_352 = 1245 := ⟨rfl, rfl⟩

/-- Joshua 15:3 (Pym 71, 3766). -/
def v0_353 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Qof, .Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Tsadi, .Nun, .He],
    [.Vav, .Ayin, .Lamed, .He],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Qof, .Dalet, .Shin],
    [.Bet, .Resh, .Nun, .Ayin],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.Alef, .Dalet, .Resh, .He],
    [.Vav, .Nun, .Samekh, .Bet],
    [.He, .Qof, .Resh, .Qof, .Ayin, .He]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 71 ∧ verseTotal .Hebrew v0_353 = 3766 := ⟨rfl, rfl⟩

/-- Joshua 15:4 (Pym 55, 2366). -/
def v0_354 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Bet, .Resh],
    [.Ayin, .Tsadi, .Mem, .Vav, .Nun, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Tav, .Tsadi, .Alef, .Vav, .Tav],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He],
    [.Zayin, .He],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Nun, .Gimel, .Bet]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 55 ∧ verseTotal .Hebrew v0_354 = 2366 := ⟨rfl, rfl⟩

/-- Joshua 15:5 (Pym 56, 2641). -/
def v0_355 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Qof, .Dalet, .Mem, .He],
    [.Yod, .MemFinal],
    [.He, .Mem, .Lamed, .Het],
    [.Ayin, .Dalet],
    [.Qof, .Tsadi, .He],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Lamed, .Pe, .Alef, .Tav],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Mem, .Lamed, .Shin, .Vav, .NunFinal],
    [.He, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.He, .Yod, .Resh, .Dalet, .NunFinal]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 56 ∧ verseTotal .Hebrew v0_355 = 2641 := ⟨rfl, rfl⟩

/-- Joshua 15:6 (Pym 56, 2461). -/
def v0_356 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Het, .Gimel, .Lamed, .He],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Ayin, .Resh, .Bet, .He],
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Bet, .NunFinal],
    [.Bet, .He, .NunFinal],
    [.Bet, .NunFinal],
    [.Resh, .Alef, .Vav, .Bet, .NunFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 56 ∧ verseTotal .Hebrew v0_356 = 2461 := ⟨rfl, rfl⟩

/-- Joshua 15:7 (Pym 101, 5454). -/
def v0_357 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Dalet, .Bet, .Resh, .He],
    [.Mem, .Ayin, .Mem, .Qof],
    [.Ayin, .Kaf, .Vav, .Resh],
    [.Vav, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.Pe, .Nun, .He],
    [.Alef, .Lamed],
    [.He, .Gimel, .Lamed, .Gimel, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Nun, .Kaf, .Het],
    [.Lamed, .Mem, .Ayin, .Lamed, .He],
    [.Alef, .Dalet, .Mem, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Nun, .Gimel, .Bet],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Vav, .Ayin, .Bet, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Mem, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Shin, .Mem, .Shin],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Tav, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Ayin, .Yod, .NunFinal],
    [.Resh, .Gimel, .Lamed]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 101 ∧ verseTotal .Hebrew v0_357 = 5454 := ⟨rfl, rfl⟩

/-- Joshua 15:8 (Pym 92, 4905). -/
def v0_358 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Gimel, .Yod],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Yod, .Bet, .Vav, .Samekh, .Yod],
    [.Mem, .Nun, .Gimel, .Bet],
    [.He, .Yod, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed, .He],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Gimel, .Yod],
    [.He, .Nun, .MemFinal],
    [.Yod, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Qof, .Tsadi, .He],
    [.Ayin, .Mem, .Qof],
    [.Resh, .Pe, .Alef, .Yod, .MemFinal],
    [.Tsadi, .Pe, .Nun, .He]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 92 ∧ verseTotal .Hebrew v0_358 = 4905 := ⟨rfl, rfl⟩

/-- Joshua 15:9 (Pym 70, 5044). -/
def v0_359 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Resh, .Alef, .Shin],
    [.He, .He, .Resh],
    [.Alef, .Lamed],
    [.Mem, .Ayin, .Yod, .NunFinal],
    [.Mem, .Yod],
    [.Nun, .Pe, .Tav, .Vav, .Het],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.He, .Resh],
    [.Ayin, .Pe, .Resh, .Vav, .NunFinal],
    [.Vav, .Tav, .Alef, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Ayin, .Lamed, .He],
    [.He, .Yod, .Alef],
    [.Qof, .Resh, .Yod, .Tav],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 70 ∧ verseTotal .Hebrew v0_359 = 5044 := ⟨rfl, rfl⟩

/-- Joshua 15:10 (Pym 73, 5024). -/
def v0_360 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Samekh, .Bet],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Mem, .Bet, .Ayin, .Lamed, .He],
    [.Yod, .Mem, .He],
    [.Alef, .Lamed],
    [.He, .Resh],
    [.Shin, .Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.He, .Resh],
    [.Yod, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Kaf, .Samekh, .Lamed, .Vav, .NunFinal],
    [.Vav, .Yod, .Resh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Vav, .Ayin, .Bet, .Resh],
    [.Tav, .Mem, .Nun, .He]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 73 ∧ verseTotal .Hebrew v0_360 = 5024 := ⟨rfl, rfl⟩

/-- Joshua 15:11 (Pym 76, 4395). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Lamed],
    [.Kaf, .Tav, .PeFinal],
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Vav, .Tav, .Alef, .Resh],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Shin, .Kaf, .Resh, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Bet, .Resh],
    [.He, .Resh],
    [.He, .Bet, .Ayin, .Lamed, .He],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Bet, .Nun, .Alef, .Lamed],
    [.Vav, .He, .Yod, .Vav],
    [.Tav, .Tsadi, .Alef, .Vav, .Tav],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .Mem, .He]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 76 ∧ verseTotal .Hebrew v0_361 = 4395 := ⟨rfl, rfl⟩

/-- Joshua 15:12 (Pym 46, 1369). -/
def v0_362 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Yod, .MemFinal],
    [.He, .Yod, .Mem, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed],
    [.Zayin, .He],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 46 ∧ verseTotal .Hebrew v0_362 = 1369 := ⟨rfl, rfl⟩

/-- Joshua 15:13 (Pym 68, 3915). -/
def v0_363 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .Lamed, .Bet],
    [.Bet, .NunFinal],
    [.Yod, .Pe, .Nun, .He],
    [.Nun, .Tav, .NunFinal],
    [.Het, .Lamed, .Qof],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Pe, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Yod, .He, .Vav, .Shin, .Ayin],
    [.Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Alef, .Bet, .Yod],
    [.He, .Ayin, .Nun, .Qof],
    [.He, .Yod, .Alef],
    [.Het, .Bet, .Resh, .Vav, .NunFinal]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 68 ∧ verseTotal .Hebrew v0_363 = 3915 := ⟨rfl, rfl⟩

/-- Joshua 15:14 (Pym 53, 4980). -/
def v0_364 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Shin],
    [.Mem, .Shin, .MemFinal],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Tav],
    [.Shin, .Lamed, .Vav, .Shin, .He],
    [.Bet, .Nun, .Yod],
    [.He, .Ayin, .Nun, .Qof],
    [.Alef, .Tav],
    [.Shin, .Shin, .Yod],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Mem, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Tav, .Lamed, .Mem, .Yod],
    [.Yod, .Lamed, .Yod, .Dalet, .Yod],
    [.He, .Ayin, .Nun, .Qof]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 53 ∧ verseTotal .Hebrew v0_364 = 4980 := ⟨rfl, rfl⟩

/-- Joshua 15:15 (Pym 34, 2867). -/
def v0_365 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Shin, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Pe, .Resh]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 34 ∧ verseTotal .Hebrew v0_365 = 2867 := ⟨rfl, rfl⟩

/-- Joshua 15:16 (Pym 48, 4567). -/
def v0_366 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Shin, .Resh],
    [.Yod, .Kaf, .He],
    [.Alef, .Tav],
    [.Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Kaf, .Samekh, .He],
    [.Bet, .Tav, .Yod],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 48 ∧ verseTotal .Hebrew v0_366 = 4567 := ⟨rfl, rfl⟩

/-- Joshua 15:17 (Pym 42, 2718). -/
def v0_367 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Dalet, .He],
    [.Ayin, .Tav, .Nun, .Yod, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Qof, .Nun, .Zayin],
    [.Alef, .Het, .Yod],
    [.Kaf, .Lamed, .Bet],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Kaf, .Samekh, .He],
    [.Bet, .Tav, .Vav],
    [.Lamed, .Alef, .Shin, .He]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 42 ∧ verseTotal .Hebrew v0_367 = 2718 := ⟨rfl, rfl⟩

/-- Joshua 15:18 (Pym 58, 3461). -/
def v0_368 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Bet, .Vav, .Alef, .He],
    [.Vav, .Tav, .Samekh, .Yod, .Tav, .He, .Vav],
    [.Lamed, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .Alef, .Tav],
    [.Alef, .Bet, .Yod, .He],
    [.Shin, .Dalet, .He],
    [.Vav, .Tav, .Tsadi, .Nun, .Het],
    [.Mem, .Ayin, .Lamed],
    [.He, .Het, .Mem, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He],
    [.Kaf, .Lamed, .Bet],
    [.Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 58 ∧ verseTotal .Hebrew v0_368 = 3461 := ⟨rfl, rfl⟩

/-- Joshua 15:19 (Pym 69, 7999). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Tav, .Nun, .He],
    [.Lamed, .Yod],
    [.Bet, .Resh, .Kaf, .He],
    [.Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Nun, .Gimel, .Bet],
    [.Nun, .Tav, .Tav, .Nun, .Yod],
    [.Vav, .Nun, .Tav, .Tav, .He],
    [.Lamed, .Yod],
    [.Gimel, .Lamed, .Tav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He],
    [.Alef, .Tav],
    [.Gimel, .Lamed, .Tav],
    [.Ayin, .Lamed, .Yod, .Vav, .Tav],
    [.Vav, .Alef, .Tav],
    [.Gimel, .Lamed, .Tav],
    [.Tav, .Het, .Tav, .Yod, .Vav, .Tav]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 69 ∧ verseTotal .Hebrew v0_369 = 7999 := ⟨rfl, rfl⟩

/-- Joshua 15:20 (Pym 25, 1940). -/
def v0_370 : VerseOf .Hebrew := [
    [.Zayin, .Alef, .Tav],
    [.Nun, .Het, .Lamed, .Tav],
    [.Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Het, .Tav, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 25 ∧ verseTotal .Hebrew v0_370 = 1940 := ⟨rfl, rfl⟩

/-- Joshua 15:21 (Pym 55, 1686). -/
def v0_371 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.He, .Ayin, .Resh, .Yod, .MemFinal],
    [.Mem, .Qof, .Tsadi, .He],
    [.Lamed, .Mem, .Tet, .He],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Gimel, .Bet, .Vav, .Lamed],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Bet, .Nun, .Gimel, .Bet, .He],
    [.Qof, .Bet, .Tsadi, .Alef, .Lamed],
    [.Vav, .Ayin, .Dalet, .Resh],
    [.Vav, .Yod, .Gimel, .Vav, .Resh]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 55 ∧ verseTotal .Hebrew v0_371 = 1686 := ⟨rfl, rfl⟩

/-- Joshua 15:22 (Pym 18, 451). -/
def v0_372 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Yod, .Nun, .He],
    [.Vav, .Dalet, .Yod, .Mem, .Vav, .Nun, .He],
    [.Vav, .Ayin, .Dalet, .Ayin, .Dalet, .He]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 18 ∧ verseTotal .Hebrew v0_372 = 451 := ⟨rfl, rfl⟩

/-- Joshua 15:23 (Pym 14, 1236). -/
def v0_373 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Dalet, .Shin],
    [.Vav, .Het, .Tsadi, .Vav, .Resh],
    [.Vav, .Yod, .Tav, .Nun, .NunFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 14 ∧ verseTotal .Hebrew v0_373 = 1236 := ⟨rfl, rfl⟩

/-- Joshua 15:24 (Pym 13, 696). -/
def v0_374 : VerseOf .Hebrew := [
    [.Zayin, .Yod, .PeFinal],
    [.Vav, .Tet, .Lamed, .MemFinal],
    [.Vav, .Bet, .Ayin, .Lamed, .Vav, .Tav]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 13 ∧ verseTotal .Hebrew v0_374 = 696 := ⟨rfl, rfl⟩

/-- Joshua 15:25 (Pym 27, 2123). -/
def v0_375 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Vav, .Resh],
    [.Het, .Dalet, .Tav, .He],
    [.Vav, .Qof, .Resh, .Yod, .Vav, .Tav],
    [.Het, .Tsadi, .Resh, .Vav, .NunFinal],
    [.He, .Yod, .Alef],
    [.Het, .Tsadi, .Vav, .Resh]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 27 ∧ verseTotal .Hebrew v0_375 = 2123 := ⟨rfl, rfl⟩

/-- Joshua 15:26 (Pym 13, 588). -/
def v0_376 : VerseOf .Hebrew := [
    [.Alef, .Mem, .MemFinal],
    [.Vav, .Shin, .Mem, .Ayin],
    [.Vav, .Mem, .Vav, .Lamed, .Dalet, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 13 ∧ verseTotal .Hebrew v0_376 = 588 := ⟨rfl, rfl⟩

/-- Joshua 15:27 (Pym 20, 1263). -/
def v0_377 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh],
    [.Gimel, .Dalet, .He],
    [.Vav, .Het, .Shin, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Yod, .Tav],
    [.Pe, .Lamed, .Tet]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 20 ∧ verseTotal .Hebrew v0_377 = 1263 := ⟨rfl, rfl⟩

/-- Joshua 15:28 (Pym 23, 1737). -/
def v0_378 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tsadi, .Resh],
    [.Shin, .Vav, .Ayin, .Lamed],
    [.Vav, .Bet, .Alef, .Resh],
    [.Shin, .Bet, .Ayin],
    [.Vav, .Bet, .Zayin, .Yod, .Vav, .Tav, .Yod, .He]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 23 ∧ verseTotal .Hebrew v0_378 = 1737 := ⟨rfl, rfl⟩

/-- Joshua 15:29 (Pym 13, 449). -/
def v0_379 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Lamed, .He],
    [.Vav, .Ayin, .Yod, .Yod, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .MemFinal]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 13 ∧ verseTotal .Hebrew v0_379 = 449 := ⟨rfl, rfl⟩

/-- Joshua 15:30 (Pym 17, 862). -/
def v0_380 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Tav, .Vav, .Lamed, .Dalet],
    [.Vav, .Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Het, .Resh, .Mem, .He]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 17 ∧ verseTotal .Hebrew v0_380 = 862 := ⟨rfl, rfl⟩

/-- Joshua 15:31 (Pym 17, 605). -/
def v0_381 : VerseOf .Hebrew := [
    [.Vav, .Tsadi, .Qof, .Lamed, .Gimel],
    [.Vav, .Mem, .Dalet, .Mem, .Nun, .He],
    [.Vav, .Samekh, .Nun, .Samekh, .Nun, .He]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 17 ∧ verseTotal .Hebrew v0_381 = 605 := ⟨rfl, rfl⟩

/-- Joshua 15:32 (Pym 43, 3412). -/
def v0_382 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Alef, .Vav, .Tav],
    [.Vav, .Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Vav, .Resh, .Mem, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Shin, .Ayin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 43 ∧ verseTotal .Hebrew v0_382 = 3412 := ⟨rfl, rfl⟩

/-- Joshua 15:33 (Pym 21, 1888). -/
def v0_383 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Pe, .Lamed, .He],
    [.Alef, .Shin, .Tav, .Alef, .Vav, .Lamed],
    [.Vav, .Tsadi, .Resh, .Ayin, .He],
    [.Vav, .Alef, .Shin, .Nun, .He]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 21 ∧ verseTotal .Hebrew v0_383 = 1888 := ⟨rfl, rfl⟩

/-- Joshua 15:34 (Pym 23, 991). -/
def v0_384 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Nun, .Vav, .Het],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Gimel, .Nun, .Yod, .MemFinal],
    [.Tav, .Pe, .Vav, .Het],
    [.Vav, .He, .Ayin, .Yod, .Nun, .MemFinal]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 23 ∧ verseTotal .Hebrew v0_384 = 991 := ⟨rfl, rfl⟩

/-- Joshua 15:35 (Pym 19, 1325). -/
def v0_385 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Mem, .Vav, .Tav],
    [.Vav, .Ayin, .Dalet, .Lamed, .MemFinal],
    [.Shin, .Vav, .Kaf, .He],
    [.Vav, .Ayin, .Zayin, .Qof, .He]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 19 ∧ verseTotal .Hebrew v0_385 = 1325 := ⟨rfl, rfl⟩

/-- Joshua 15:36 (Pym 45, 3589). -/
def v0_386 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Dalet, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .He, .Gimel, .Dalet, .Resh, .He],
    [.Vav, .Gimel, .Dalet, .Resh, .Tav, .Yod, .MemFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .Bet, .Ayin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 45 ∧ verseTotal .Hebrew v0_386 = 3589 := ⟨rfl, rfl⟩

/-- Joshua 15:37 (Pym 15, 603). -/
def v0_387 : VerseOf .Hebrew := [
    [.Tsadi, .Nun, .NunFinal],
    [.Vav, .Het, .Dalet, .Shin, .He],
    [.Vav, .Mem, .Gimel, .Dalet, .Lamed],
    [.Gimel, .Dalet]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 15 ∧ verseTotal .Hebrew v0_387 = 603 := ⟨rfl, rfl⟩

/-- Joshua 15:38 (Pym 17, 933). -/
def v0_388 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Lamed, .Ayin, .NunFinal],
    [.Vav, .He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Qof, .Tav, .Alef, .Lamed]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 17 ∧ verseTotal .Hebrew v0_388 = 933 := ⟨rfl, rfl⟩

/-- Joshua 15:39 (Pym 15, 1123). -/
def v0_389 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Bet, .Tsadi, .Qof, .Tav],
    [.Vav, .Ayin, .Gimel, .Lamed, .Vav, .NunFinal]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 15 ∧ verseTotal .Hebrew v0_389 = 1123 := ⟨rfl, rfl⟩

/-- Joshua 15:40 (Pym 16, 994). -/
def v0_390 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Bet, .Vav, .NunFinal],
    [.Vav, .Lamed, .Het, .Mem, .Samekh],
    [.Vav, .Kaf, .Tav, .Lamed, .Yod, .Shin]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 16 ∧ verseTotal .Hebrew v0_390 = 994 := ⟨rfl, rfl⟩

/-- Joshua 15:41 (Pym 40, 3284). -/
def v0_391 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Gimel, .Vav, .NunFinal],
    [.Vav, .Nun, .Ayin, .Mem, .He],
    [.Vav, .Mem, .Qof, .Dalet, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Shin, .Shin],
    [.Ayin, .Shin, .Resh, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 40 ∧ verseTotal .Hebrew v0_391 = 3284 := ⟨rfl, rfl⟩

/-- Joshua 15:42 (Pym 12, 1189). -/
def v0_392 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .He],
    [.Vav, .Ayin, .Tav, .Resh],
    [.Vav, .Ayin, .Shin, .NunFinal]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 12 ∧ verseTotal .Hebrew v0_392 = 1189 := ⟨rfl, rfl⟩

/-- Joshua 15:43 (Pym 15, 1024). -/
def v0_393 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Vav, .Alef, .Shin, .Nun, .He],
    [.Vav, .Nun, .Tsadi, .Yod, .Bet]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 15 ∧ verseTotal .Hebrew v0_393 = 1024 := ⟨rfl, rfl⟩

/-- Joshua 15:44 (Pym 32, 2278). -/
def v0_394 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Ayin, .Yod, .Lamed, .He],
    [.Vav, .Alef, .Kaf, .Zayin, .Yod, .Bet],
    [.Vav, .Mem, .Resh, .Alef, .Shin, .He],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Tav, .Shin, .Ayin],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 32 ∧ verseTotal .Hebrew v0_394 = 2278 := ⟨rfl, rfl⟩

/-- Joshua 15:45 (Pym 17, 1218). -/
def v0_395 : VerseOf .Hebrew := [
    [.Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 17 ∧ verseTotal .Hebrew v0_395 = 1218 := ⟨rfl, rfl⟩

/-- Joshua 15:46 (Pym 31, 1876). -/
def v0_396 : VerseOf .Hebrew := [
    [.Mem, .Ayin, .Qof, .Resh, .Vav, .NunFinal],
    [.Vav, .Yod, .Mem, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He, .NunFinal]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 31 ∧ verseTotal .Hebrew v0_396 = 1876 := ⟨rfl, rfl⟩

/-- Joshua 15:47 (Pym 56, 2677). -/
def v0_397 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Dalet, .Vav, .Dalet],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He],
    [.Ayin, .Zayin, .He],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He],
    [.Vav, .Het, .Tsadi, .Resh, .Yod, .He],
    [.Ayin, .Dalet],
    [.Nun, .Het, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .MemFinal],
    [.He, .Gimel, .Bet, .Vav, .Lamed],
    [.Vav, .Gimel, .Bet, .Vav, .Lamed]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 56 ∧ verseTotal .Hebrew v0_397 = 2677 := ⟨rfl, rfl⟩

/-- Joshua 15:48 (Pym 18, 1726). -/
def v0_398 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Resh],
    [.Shin, .Mem, .Yod, .Resh],
    [.Vav, .Yod, .Tav, .Yod, .Resh],
    [.Vav, .Shin, .Vav, .Kaf, .He]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 18 ∧ verseTotal .Hebrew v0_398 = 1726 := ⟨rfl, rfl⟩

/-- Joshua 15:49 (Pym 18, 1118). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Dalet, .Nun, .He],
    [.Vav, .Qof, .Resh, .Yod, .Tav],
    [.Samekh, .Nun, .He],
    [.He, .Yod, .Alef],
    [.Dalet, .Bet, .Resh]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 18 ∧ verseTotal .Hebrew v0_399 = 1118 := ⟨rfl, rfl⟩
