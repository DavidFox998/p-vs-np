/-!
# The Tapestry — Tanakh 13-Jer, part 3 of 4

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


/-- Jeremiah 32:16 (Pym 45, 3421). -/
def v2_0 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Samekh, .Pe, .Resh],
    [.He, .Mem, .Qof, .Nun, .He],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_0_pair : verseCount .Hebrew v2_0 = 45 ∧ verseTotal .Hebrew v2_0 = 3421 := ⟨rfl, rfl⟩

/-- Jeremiah 32:17 (Pym 70, 3843). -/
def v2_1 : VerseOf .Hebrew := [
    [.Alef, .He, .He],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Tav, .He],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Kaf, .Het, .KafFinal],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Bet, .Zayin, .Resh, .Ayin, .KafFinal],
    [.He, .Nun, .Tet, .Vav, .Yod, .He],
    [.Lamed, .Alef],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Mem, .Mem, .KafFinal],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_1_pair : verseCount .Hebrew v2_1 = 70 ∧ verseTotal .Hebrew v2_1 = 3843 := ⟨rfl, rfl⟩

/-- Jeremiah 32:18 (Pym 65, 3280). -/
def v2_2 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Het, .Samekh, .Dalet],
    [.Lamed, .Alef, .Lamed, .Pe, .Yod, .MemFinal],
    [.Vav, .Mem, .Shin, .Lamed, .MemFinal],
    [.Ayin, .Vav, .NunFinal],
    [.Alef, .Bet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Het, .Yod, .Qof],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.He, .Alef, .Lamed],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Gimel, .Bet, .Vav, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_2_pair : verseCount .Hebrew v2_2 = 65 ∧ verseTotal .Hebrew v2_2 = 3280 := ⟨rfl, rfl⟩

/-- Jeremiah 32:19 (Pym 68, 4254). -/
def v2_3 : VerseOf .Hebrew := [
    [.Gimel, .Dalet, .Lamed],
    [.He, .Ayin, .Tsadi, .He],
    [.Vav, .Resh, .Bet],
    [.He, .Ayin, .Lamed, .Yod, .Lamed, .Yod, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Pe, .Qof, .Het, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Kaf, .Dalet, .Resh, .Kaf, .Yod, .Vav],
    [.Vav, .Kaf, .Pe, .Resh, .Yod],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Vav]
  ]
theorem v2_3_pair : verseCount .Hebrew v2_3 = 68 ∧ verseTotal .Hebrew v2_3 = 4254 := ⟨rfl, rfl⟩

/-- Jeremiah 32:20 (Pym 62, 5315). -/
def v2_4 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Tav],
    [.Alef, .Tav, .Vav, .Tav],
    [.Vav, .Mem, .Pe, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Bet, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Alef, .Dalet, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Shin, .MemFinal],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_4_pair : verseCount .Hebrew v2_4 = 62 ∧ verseTotal .Hebrew v2_4 = 5315 := ⟨rfl, rfl⟩

/-- Jeremiah 32:21 (Pym 68, 4886). -/
def v2_5 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tsadi, .Alef],
    [.Alef, .Tav],
    [.Ayin, .Mem, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Tav, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Vav, .Pe, .Tav, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Zayin, .Qof, .He],
    [.Vav, .Bet, .Alef, .Zayin, .Resh, .Vav, .Ayin],
    [.Nun, .Tet, .Vav, .Yod, .He],
    [.Vav, .Bet, .Mem, .Vav, .Resh, .Alef],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_5_pair : verseCount .Hebrew v2_5 = 68 ∧ verseTotal .Hebrew v2_5 = 4886 := ⟨rfl, rfl⟩

/-- Jeremiah 32:22 (Pym 50, 5800). -/
def v2_6 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Alef, .Bet, .Vav, .Tav, .MemFinal],
    [.Lamed, .Tav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Zayin, .Bet, .Tav],
    [.Het, .Lamed, .Bet],
    [.Vav, .Dalet, .Bet, .Shin]
  ]
theorem v2_6_pair : verseCount .Hebrew v2_6 = 50 ∧ verseTotal .Hebrew v2_6 = 5800 := ⟨rfl, rfl⟩

/-- Jeremiah 32:23 (Pym 83, 7733). -/
def v2_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Vav, .Yod, .Resh, .Shin, .Vav],
    [.Alef, .Tav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed, .KafFinal],
    [.Vav, .Bet, .Tav, .Resh, .Vav, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Yod, .Tav, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Ayin, .Shin, .Vav],
    [.Vav, .Tav, .Qof, .Resh, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_7_pair : verseCount .Hebrew v2_7 = 83 ∧ verseTotal .Hebrew v2_7 = 7733 := ⟨rfl, rfl⟩

/-- Jeremiah 32:24 (Pym 86, 4778). -/
def v2_8 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Samekh, .Lamed, .Lamed, .Vav, .Tav],
    [.Bet, .Alef, .Vav],
    [.He, .Ayin, .Yod, .Resh],
    [.Lamed, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Het, .Resh, .Bet],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Vav, .He, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.He, .Yod, .He],
    [.Vav, .He, .Nun, .KafFinal],
    [.Resh, .Alef, .He]
  ]
theorem v2_8_pair : verseCount .Hebrew v2_8 = 86 ∧ verseTotal .Hebrew v2_8 = 4778 := ⟨rfl, rfl⟩

/-- Jeremiah 32:25 (Pym 58, 3266). -/
def v2_9 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Qof, .Nun, .He],
    [.Lamed, .KafFinal],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Vav, .He, .Ayin, .Dalet],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_9_pair : verseCount .Hebrew v2_9 = 58 ∧ verseTotal .Hebrew v2_9 = 3266 := ⟨rfl, rfl⟩

/-- Jeremiah 32:26 (Pym 23, 836). -/
def v2_10 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_10_pair : verseCount .Hebrew v2_10 = 23 ∧ verseTotal .Hebrew v2_10 = 836 := ⟨rfl, rfl⟩

/-- Jeremiah 32:27 (Pym 33, 1267). -/
def v2_11 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.He, .Mem, .Mem, .Nun, .Yod],
    [.Yod, .Pe, .Lamed, .Alef],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_11_pair : verseCount .Hebrew v2_11 = 33 ∧ verseTotal .Hebrew v2_11 = 1267 := ⟨rfl, rfl⟩

/-- Jeremiah 32:28 (Pym 62, 3285). -/
def v2_12 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v2_12_pair : verseCount .Hebrew v2_12 = 62 ∧ verseTotal .Hebrew v2_12 = 3285 := ⟨rfl, rfl⟩

/-- Jeremiah 32:29 (Pym 111, 7327). -/
def v2_13 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Tsadi, .Yod, .Tav, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Shin],
    [.Vav, .Shin, .Resh, .Pe, .Vav, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Gimel, .Gimel, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Ayin, .Lamed],
    [.Vav, .He, .Samekh, .Kaf, .Vav],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Ayin, .Samekh, .Nun, .Yod]
  ]
theorem v2_13_pair : verseCount .Hebrew v2_13 = 111 ∧ verseTotal .Hebrew v2_13 = 7327 := ⟨rfl, rfl⟩

/-- Jeremiah 32:30 (Pym 82, 4333). -/
def v2_14 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Yod, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .KafFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.He, .Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Nun, .Ayin, .Resh, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .KafFinal],
    [.Mem, .Kaf, .Ayin, .Samekh, .Yod, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Bet, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_14_pair : verseCount .Hebrew v2_14 = 82 ∧ verseTotal .Hebrew v2_14 = 4333 := ⟨rfl, rfl⟩

/-- Jeremiah 32:31 (Pym 67, 3843). -/
def v2_15 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Alef, .Pe, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Het, .Mem, .Tav, .Yod],
    [.He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .NunFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .He],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .He, .Samekh, .Yod, .Resh, .He],
    [.Mem, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod]
  ]
theorem v2_15_pair : verseCount .Hebrew v2_15 = 67 ∧ verseTotal .Hebrew v2_15 = 3843 := ⟨rfl, rfl⟩

/-- Jeremiah 32:32 (Pym 85, 4908). -/
def v2_16 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .Kaf, .Ayin, .Samekh, .Nun, .Yod],
    [.He, .Mem, .He],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .MemFinal],
    [.Shin, .Resh, .Yod, .He, .MemFinal],
    [.Kaf, .He, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Nun, .Bet, .Yod, .Alef, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_16_pair : verseCount .Hebrew v2_16 = 85 ∧ verseTotal .Hebrew v2_16 = 4908 := ⟨rfl, rfl⟩

/-- Jeremiah 32:33 (Pym 51, 3137). -/
def v2_17 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Pe, .Nun, .Vav],
    [.Alef, .Lamed, .Yod],
    [.Ayin, .Resh, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Dalet],
    [.Alef, .Tav, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Mem, .Dalet],
    [.Vav, .Alef, .Yod, .Nun, .MemFinal],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Lamed, .Qof, .Het, .Tav],
    [.Mem, .Vav, .Samekh, .Resh]
  ]
theorem v2_17_pair : verseCount .Hebrew v2_17 = 51 ∧ verseTotal .Hebrew v2_17 = 3137 := ⟨rfl, rfl⟩

/-- Jeremiah 32:34 (Pym 36, 2741). -/
def v2_18 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Yod, .Mem, .Vav],
    [.Shin, .Qof, .Vav, .Tsadi, .Yod, .He, .MemFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Lamed, .Tet, .Mem, .Alef, .Vav]
  ]
theorem v2_18_pair : verseCount .Hebrew v2_18 = 36 ∧ verseTotal .Hebrew v2_18 = 2741 := ⟨rfl, rfl⟩

/-- Jeremiah 32:35 (Pym 107, 7691). -/
def v2_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Nun, .Vav],
    [.Alef, .Tav],
    [.Bet, .Mem, .Vav, .Tav],
    [.He, .Bet, .Ayin, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Yod, .Alef],
    [.Bet, .NunFinal],
    [.He, .Nun, .MemFinal],
    [.Lamed, .He, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Tsadi, .Vav, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Lamed, .Tav, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.He, .Tav, .Vav, .Ayin, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Het, .Tet, .Yod],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_19_pair : verseCount .Hebrew v2_19 = 107 ∧ verseTotal .Hebrew v2_19 = 7691 := ⟨rfl, rfl⟩

/-- Jeremiah 32:36 (Pym 73, 4773). -/
def v2_20 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh]
  ]
theorem v2_20_pair : verseCount .Hebrew v2_20 = 73 ∧ verseTotal .Hebrew v2_20 = 4773 := ⟨rfl, rfl⟩

/-- Jeremiah 32:37 (Pym 76, 5181). -/
def v2_21 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Qof, .Bet, .Tsadi, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Bet, .Qof, .Tsadi, .PeFinal],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Tet, .Het]
  ]
theorem v2_21_pair : verseCount .Hebrew v2_21 = 76 ∧ verseTotal .Hebrew v2_21 = 5181 := ⟨rfl, rfl⟩

/-- Jeremiah 32:38 (Pym 26, 486). -/
def v2_22 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Yod],
    [.Lamed, .Ayin, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v2_22_pair : verseCount .Hebrew v2_22 = 26 ∧ verseTotal .Hebrew v2_22 = 486 := ⟨rfl, rfl⟩

/-- Jeremiah 32:39 (Pym 56, 2576). -/
def v2_23 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet],
    [.Alef, .Het, .Dalet],
    [.Vav, .Dalet, .Resh, .KafFinal],
    [.Alef, .Het, .Dalet],
    [.Lamed, .Yod, .Resh, .Alef, .He],
    [.Alef, .Vav, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Lamed, .Tet, .Vav, .Bet],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Bet, .Nun, .Yod, .He, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal]
  ]
theorem v2_23_pair : verseCount .Hebrew v2_23 = 56 ∧ verseTotal .Hebrew v2_23 = 2576 := ⟨rfl, rfl⟩

/-- Jeremiah 32:40 (Pym 71, 5580). -/
def v2_24 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Resh, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Mem, .Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Lamed, .He, .Yod, .Tet, .Yod, .Bet, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Alef, .Tav, .Yod],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Samekh, .Vav, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod]
  ]
theorem v2_24_pair : verseCount .Hebrew v2_24 = 71 ∧ verseTotal .Hebrew v2_24 = 5580 := ⟨rfl, rfl⟩

/-- Jeremiah 32:41 (Pym 52, 4000). -/
def v2_25 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Shin, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .He, .Tet, .Yod, .Bet],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Mem, .Tav],
    [.Bet, .Kaf, .Lamed],
    [.Lamed, .Bet, .Yod],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v2_25_pair : verseCount .Hebrew v2_25 = 52 ∧ verseTotal .Hebrew v2_25 = 4000 := ⟨rfl, rfl⟩

/-- Jeremiah 32:42 (Pym 85, 4401). -/
def v2_26 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Gimel, .Dalet, .Vav, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_26_pair : verseCount .Hebrew v2_26 = 85 ∧ verseTotal .Hebrew v2_26 = 4401 := ⟨rfl, rfl⟩

/-- Jeremiah 32:43 (Pym 60, 3969). -/
def v2_27 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Qof, .Nun, .He],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Shin, .Mem, .Mem, .He],
    [.He, .Yod, .Alef],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_27_pair : verseCount .Hebrew v2_27 = 60 ∧ verseTotal .Hebrew v2_27 = 3969 := ⟨rfl, rfl⟩

/-- Jeremiah 32:44 (Pym 113, 7087). -/
def v2_28 : VerseOf .Hebrew := [
    [.Shin, .Dalet, .Vav, .Tav],
    [.Bet, .Kaf, .Samekh, .PeFinal],
    [.Yod, .Qof, .Nun, .Vav],
    [.Vav, .Kaf, .Tav, .Vav, .Bet],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Vav, .Het, .Tav, .Vav, .MemFinal],
    [.Vav, .He, .Ayin, .Dalet],
    [.Ayin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Bet, .Samekh, .Bet, .Yod, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.He, .He, .Resh],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.He, .Nun, .Gimel, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_28_pair : verseCount .Hebrew v2_28 = 113 ∧ verseTotal .Hebrew v2_28 = 7087 := ⟨rfl, rfl⟩

/-- Jeremiah 33:1 (Pym 49, 2675). -/
def v2_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Shin, .Nun, .Yod, .Tav],
    [.Vav, .He, .Vav, .Alef],
    [.Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_29_pair : verseCount .Hebrew v2_29 = 49 ∧ verseTotal .Hebrew v2_29 = 2675 := ⟨rfl, rfl⟩

/-- Jeremiah 33:2 (Pym 37, 1903). -/
def v2_30 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .He],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Vav, .Tsadi, .Resh],
    [.Alef, .Vav, .Tav, .He],
    [.Lamed, .He, .Kaf, .Yod, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_30_pair : verseCount .Hebrew v2_30 = 37 ∧ verseTotal .Hebrew v2_30 = 1903 := ⟨rfl, rfl⟩

/-- Jeremiah 33:3 (Pym 37, 2270). -/
def v2_31 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Alef, .Ayin, .Nun, .KafFinal],
    [.Vav, .Alef, .Gimel, .Yod, .Dalet, .He],
    [.Lamed, .KafFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Bet, .Tsadi, .Resh, .Vav, .Tav],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Tav, .MemFinal]
  ]
theorem v2_31_pair : verseCount .Hebrew v2_31 = 37 ∧ verseTotal .Hebrew v2_31 = 2270 := ⟨rfl, rfl⟩

/-- Jeremiah 33:4 (Pym 69, 4176). -/
def v2_32 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed],
    [.Bet, .Tav, .Yod],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Tav, .Yod],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Nun, .Tav, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Samekh, .Lamed, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Lamed],
    [.He, .Het, .Resh, .Bet]
  ]
theorem v2_32_pair : verseCount .Hebrew v2_32 = 69 ∧ verseTotal .Hebrew v2_32 = 4176 := ⟨rfl, rfl⟩

/-- Jeremiah 33:5 (Pym 81, 6662). -/
def v2_33 : VerseOf .Hebrew := [
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Mem, .Lamed, .Alef, .MemFinal],
    [.Alef, .Tav],
    [.Pe, .Gimel, .Resh, .Yod],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .Yod, .Tav, .Yod],
    [.Bet, .Alef, .Pe, .Yod],
    [.Vav, .Bet, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.He, .Samekh, .Tav, .Resh, .Tav, .Yod],
    [.Pe, .Nun, .Yod],
    [.Mem, .He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Resh, .Ayin, .Tav, .MemFinal]
  ]
theorem v2_33_pair : verseCount .Hebrew v2_33 = 81 ∧ verseTotal .Hebrew v2_33 = 6662 := ⟨rfl, rfl⟩

/-- Jeremiah 33:6 (Pym 47, 4012). -/
def v2_34 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Lamed, .He],
    [.Alef, .Resh, .Kaf, .He],
    [.Vav, .Mem, .Resh, .Pe, .Alef],
    [.Vav, .Resh, .Pe, .Alef, .Tav, .Yod, .MemFinal],
    [.Vav, .Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Lamed, .He, .MemFinal],
    [.Ayin, .Tav, .Resh, .Tav],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Vav, .Alef, .Mem, .Tav]
  ]
theorem v2_34_pair : verseCount .Hebrew v2_34 = 47 ∧ verseTotal .Hebrew v2_34 = 4012 := ⟨rfl, rfl⟩

/-- Jeremiah 33:7 (Pym 42, 4604). -/
def v2_35 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .MemFinal],
    [.Kaf, .Bet, .Resh, .Alef, .Shin, .Nun, .He]
  ]
theorem v2_35_pair : verseCount .Hebrew v2_35 = 42 ∧ verseTotal .Hebrew v2_35 = 4604 := ⟨rfl, rfl⟩

/-- Jeremiah 33:8 (Pym 60, 4218). -/
def v2_36 : VerseOf .Hebrew := [
    [.Vav, .Tet, .He, .Resh, .Tav, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Samekh, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .Kaf, .Vav, .Lamed],
    [.Ayin, .Vav, .Nun, .Vav, .Tav, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Pe, .Shin, .Ayin, .Vav],
    [.Bet, .Yod]
  ]
theorem v2_36_pair : verseCount .Hebrew v2_36 = 60 ∧ verseTotal .Hebrew v2_36 = 4218 := ⟨rfl, rfl⟩

/-- Jeremiah 33:9 (Pym 108, 8319). -/
def v2_37 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Yod],
    [.Lamed, .Shin, .MemFinal],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Lamed, .Tav, .He, .Lamed, .He],
    [.Vav, .Lamed, .Tav, .Pe, .Alef, .Resh, .Tav],
    [.Lamed, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Pe, .Het, .Dalet, .Vav],
    [.Vav, .Resh, .Gimel, .Zayin, .Vav],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Tet, .Vav, .Bet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Lamed, .He]
  ]
theorem v2_37_pair : verseCount .Hebrew v2_37 = 108 ∧ verseTotal .Hebrew v2_37 = 8319 := ⟨rfl, rfl⟩

/-- Jeremiah 33:10 (Pym 109, 5698). -/
def v2_38 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .Shin, .Mem, .Ayin],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Het, .Resh, .Bet],
    [.He, .Vav, .Alef],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Bet, .He, .Mem, .He],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Nun, .Shin, .Mem, .Vav, .Tav],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Vav, .Mem, .Alef, .Yod, .NunFinal],
    [.Bet, .He, .Mem, .He]
  ]
theorem v2_38_pair : verseCount .Hebrew v2_38 = 109 ∧ verseTotal .Hebrew v2_38 = 5698 := ⟨rfl, rfl⟩

/-- Jeremiah 33:11 (Pym 117, 7348). -/
def v2_39 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Shin, .Shin, .Vav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Mem, .Het, .He],
    [.Qof, .Vav, .Lamed],
    [.Het, .Tav, .NunFinal],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Kaf, .Lamed, .He],
    [.Qof, .Vav, .Lamed],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.He, .Vav, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Tet, .Vav, .Bet],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Ayin, .Vav, .Lamed, .MemFinal],
    [.Het, .Samekh, .Dalet, .Vav],
    [.Mem, .Bet, .Alef, .Yod, .MemFinal],
    [.Tav, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Bet, .Resh, .Alef, .Shin, .Nun, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_39_pair : verseCount .Hebrew v2_39 = 117 ∧ verseTotal .Hebrew v2_39 = 7348 := ⟨rfl, rfl⟩

/-- Jeremiah 33:12 (Pym 71, 2847). -/
def v2_40 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Yod, .He, .Yod, .He],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.He, .Het, .Resh, .Bet],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Dalet],
    [.Bet, .He, .Mem, .He],
    [.Vav, .Bet, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .Vav],
    [.Nun, .Vav, .He],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Bet, .Tsadi, .Yod, .MemFinal],
    [.Tsadi, .Alef, .NunFinal]
  ]
theorem v2_40_pair : verseCount .Hebrew v2_40 = 71 ∧ verseTotal .Hebrew v2_40 = 2847 := ⟨rfl, rfl⟩

/-- Jeremiah 33:13 (Pym 86, 4428). -/
def v2_41 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .He, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.He, .Shin, .Pe, .Lamed, .He],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.He, .Nun, .Gimel, .Bet],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Bet, .Samekh, .Bet, .Yod, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Dalet],
    [.Tav, .Ayin, .Bet, .Resh, .Nun, .He],
    [.He, .Tsadi, .Alef, .NunFinal],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Mem, .Vav, .Nun, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_41_pair : verseCount .Hebrew v2_41 = 86 ∧ verseTotal .Hebrew v2_41 = 4428 := ⟨rfl, rfl⟩

/-- Jeremiah 33:14 (Pym 63, 4174). -/
def v2_42 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Qof, .Mem, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Tet, .Vav, .Bet],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_42_pair : verseCount .Hebrew v2_42 = 63 ∧ verseTotal .Hebrew v2_42 = 4174 := ⟨rfl, rfl⟩

/-- Jeremiah 33:15 (Pym 49, 2489). -/
def v2_43 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Vav, .Bet, .Ayin, .Tav],
    [.He, .He, .Yod, .Alef],
    [.Alef, .Tsadi, .Mem, .Yod, .Het],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Tsadi, .Mem, .Het],
    [.Tsadi, .Dalet, .Qof, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Tsadi, .Dalet, .Qof, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_43_pair : verseCount .Hebrew v2_43 = 49 ∧ verseTotal .Hebrew v2_43 = 2489 := ⟨rfl, rfl⟩

/-- Jeremiah 33:16 (Pym 54, 3516). -/
def v2_44 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Mem, .Yod, .MemFinal],
    [.He, .He, .MemFinal],
    [.Tav, .Vav, .Shin, .Ayin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Tav, .Shin, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Bet, .Tet, .Het],
    [.Vav, .Zayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Resh, .Alef],
    [.Lamed, .He],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof, .Nun, .Vav]
  ]
theorem v2_44_pair : verseCount .Hebrew v2_44 = 54 ∧ verseTotal .Hebrew v2_44 = 3516 := ⟨rfl, rfl⟩

/-- Jeremiah 33:17 (Pym 40, 2784). -/
def v2_45 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Lamed, .Dalet, .Vav, .Dalet],
    [.Alef, .Yod, .Shin],
    [.Yod, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed]
  ]
theorem v2_45_pair : verseCount .Hebrew v2_45 = 40 ∧ verseTotal .Hebrew v2_45 = 2784 := ⟨rfl, rfl⟩

/-- Jeremiah 33:18 (Pym 58, 2711). -/
def v2_46 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Lamed, .Pe, .Nun, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Mem, .Qof, .Tet, .Yod, .Resh],
    [.Mem, .Nun, .Het, .He],
    [.Vav, .Ayin, .Shin, .He],
    [.Zayin, .Bet, .Het],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_46_pair : verseCount .Hebrew v2_46 = 58 ∧ verseTotal .Hebrew v2_46 = 2711 := ⟨rfl, rfl⟩

/-- Jeremiah 33:19 (Pym 24, 842). -/
def v2_47 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Vav, .Resh]
  ]
theorem v2_47_pair : verseCount .Hebrew v2_47 = 24 ∧ verseTotal .Hebrew v2_47 = 842 := ⟨rfl, rfl⟩

/-- Jeremiah 33:20 (Pym 62, 4800). -/
def v2_48 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Tav, .Pe, .Resh, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Yod, .Vav, .Tav],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Bet, .Ayin, .Tav, .MemFinal]
  ]
theorem v2_48_pair : verseCount .Hebrew v2_48 = 62 ∧ verseTotal .Hebrew v2_48 = 4800 := ⟨rfl, rfl⟩

/-- Jeremiah 33:21 (Pym 56, 4250). -/
def v2_49 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Tav, .Pe, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod]
  ]
theorem v2_49_pair : verseCount .Hebrew v2_49 = 56 ∧ verseTotal .Hebrew v2_49 = 4250 := ⟨rfl, rfl⟩

/-- Jeremiah 33:22 (Pym 63, 4475). -/
def v2_50 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Pe, .Resh],
    [.Tsadi, .Bet, .Alef],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Mem, .Dalet],
    [.Het, .Vav, .Lamed],
    [.He, .Yod, .MemFinal],
    [.Kaf, .NunFinal],
    [.Alef, .Resh, .Bet, .He],
    [.Alef, .Tav],
    [.Zayin, .Resh, .Ayin],
    [.Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Lamed, .Vav, .Yod, .MemFinal],
    [.Mem, .Shin, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .Yod]
  ]
theorem v2_50_pair : verseCount .Hebrew v2_50 = 63 ∧ verseTotal .Hebrew v2_50 = 4475 := ⟨rfl, rfl⟩

/-- Jeremiah 33:23 (Pym 23, 836). -/
def v2_51 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_51_pair : verseCount .Hebrew v2_51 = 23 ∧ verseTotal .Hebrew v2_51 = 836 := ⟨rfl, rfl⟩

/-- Jeremiah 33:24 (Pym 82, 5312). -/
def v2_52 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Resh, .Alef, .Yod, .Tav],
    [.Mem, .He],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Dalet, .Bet, .Resh, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Tav, .Yod],
    [.He, .Mem, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .MemFinal],
    [.Vav, .Yod, .Mem, .Alef, .Samekh, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Mem, .Yod],
    [.Yod, .Nun, .Alef, .Tsadi, .Vav, .NunFinal],
    [.Mem, .He, .Yod, .Vav, .Tav],
    [.Ayin, .Vav, .Dalet],
    [.Gimel, .Vav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_52_pair : verseCount .Hebrew v2_52 = 82 ∧ verseTotal .Hebrew v2_52 = 5312 := ⟨rfl, rfl⟩

/-- Jeremiah 33:25 (Pym 45, 3145). -/
def v2_53 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Bet, .Resh, .Yod, .Tav, .Yod],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Lamed, .Yod, .Lamed, .He],
    [.Het, .Qof, .Vav, .Tav],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Tav, .Yod]
  ]
theorem v2_53_pair : verseCount .Hebrew v2_53 = 45 ∧ verseTotal .Hebrew v2_53 = 3145 := ⟨rfl, rfl⟩

/-- Jeremiah 33:26 (Pym 75, 5361). -/
def v2_54 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Zayin, .Resh, .Ayin],
    [.Yod, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Dalet, .Vav, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Mem, .Alef, .Samekh],
    [.Mem, .Qof, .Het, .Tav],
    [.Mem, .Zayin, .Resh, .Ayin, .Vav],
    [.Mem, .Shin, .Lamed, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Zayin, .Resh, .Ayin],
    [.Alef, .Bet, .Resh, .He, .MemFinal],
    [.Yod, .Shin, .Het, .Qof],
    [.Vav, .Yod, .Ayin, .Qof, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav, .MemFinal],
    [.Vav, .Resh, .Het, .Mem, .Tav, .Yod, .MemFinal]
  ]
theorem v2_54_pair : verseCount .Hebrew v2_54 = 75 ∧ verseTotal .Hebrew v2_54 = 5361 := ⟨rfl, rfl⟩

/-- Jeremiah 34:1 (Pym 103, 5824). -/
def v2_55 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Shin, .Lamed, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .Mem, .Yod, .MemFinal],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_55_pair : verseCount .Hebrew v2_55 = 103 ∧ verseTotal .Hebrew v2_55 = 5824 := ⟨rfl, rfl⟩

/-- Jeremiah 34:2 (Pym 94, 5681). -/
def v2_56 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_56_pair : verseCount .Hebrew v2_56 = 94 ∧ verseTotal .Hebrew v2_56 = 5681 := ⟨rfl, rfl⟩

/-- Jeremiah 34:3 (Pym 78, 6680). -/
def v2_57 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Tet],
    [.Mem, .Yod, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Tav, .Pe, .Shin],
    [.Tav, .Tav, .Pe, .Shin],
    [.Vav, .Bet, .Yod, .Dalet, .Vav],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Resh, .Alef, .Yod, .Nun, .He],
    [.Vav, .Pe, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Pe, .Yod, .KafFinal],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Vav, .Bet, .Bet, .Lamed],
    [.Tav, .Bet, .Vav, .Alef]
  ]
theorem v2_57_pair : verseCount .Hebrew v2_57 = 78 ∧ verseTotal .Hebrew v2_57 = 6680 := ⟨rfl, rfl⟩

/-- Jeremiah 34:4 (Pym 49, 2509). -/
def v2_58 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Bet]
  ]
theorem v2_58_pair : verseCount .Hebrew v2_58 = 49 ∧ verseTotal .Hebrew v2_58 = 2509 := ⟨rfl, rfl⟩

/-- Jeremiah 34:5 (Pym 91, 6222). -/
def v2_59 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav],
    [.Vav, .Kaf, .Mem, .Shin, .Resh, .Pe, .Vav, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .KafFinal],
    [.He, .Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Shin, .Resh, .Pe, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .He, .Vav, .Yod],
    [.Alef, .Dalet, .Vav, .NunFinal],
    [.Yod, .Samekh, .Pe, .Dalet, .Vav],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_59_pair : verseCount .Hebrew v2_59 = 91 ∧ verseTotal .Hebrew v2_59 = 6222 := ⟨rfl, rfl⟩

/-- Jeremiah 34:6 (Pym 53, 2268). -/
def v2_60 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_60_pair : verseCount .Hebrew v2_60 = 53 ∧ verseTotal .Hebrew v2_60 = 2268 := ⟨rfl, rfl⟩

/-- Jeremiah 34:7 (Pym 83, 4756). -/
def v2_61 : VerseOf .Hebrew := [
    [.Vav, .Het, .Yod, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Nun, .Vav, .Tav, .Resh, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Lamed, .Kaf, .Yod, .Shin],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Zayin, .Qof, .He],
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Ayin, .Resh, .Yod],
    [.Mem, .Bet, .Tsadi, .Resh]
  ]
theorem v2_61_pair : verseCount .Hebrew v2_61 = 83 ∧ verseTotal .Hebrew v2_61 = 4756 := ⟨rfl, rfl⟩

/-- Jeremiah 34:8 (Pym 74, 5733). -/
def v2_62 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .Resh, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Dalet, .Resh, .Vav, .Resh]
  ]
theorem v2_62_pair : verseCount .Hebrew v2_62 = 74 ∧ verseTotal .Hebrew v2_62 = 5733 := ⟨rfl, rfl⟩

/-- Jeremiah 34:9 (Pym 65, 4665). -/
def v2_63 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Pe, .Het, .Tav, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod],
    [.Vav, .He, .Ayin, .Bet, .Resh, .Yod, .He],
    [.Het, .Pe, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .MemFinal],
    [.Bet, .Yod, .He, .Vav, .Dalet, .Yod],
    [.Alef, .Het, .Yod, .He, .Vav],
    [.Alef, .Yod, .Shin]
  ]
theorem v2_63_pair : verseCount .Hebrew v2_63 = 65 ∧ verseTotal .Hebrew v2_63 = 4665 := ⟨rfl, rfl⟩

/-- Jeremiah 34:10 (Pym 84, 6906). -/
def v2_64 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Vav],
    [.Bet, .Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Pe, .Het, .Tav, .Vav],
    [.Het, .Pe, .Shin, .Yod, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Ayin, .Bet, .Dalet],
    [.Bet, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav]
  ]
theorem v2_64_pair : verseCount .Hebrew v2_64 = 84 ∧ verseTotal .Hebrew v2_64 = 6906 := ⟨rfl, rfl⟩

/-- Jeremiah 34:11 (Pym 67, 5344). -/
def v2_65 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Shin, .Pe, .Het, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Het, .Pe, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Kaf, .Bet, .Yod, .Shin, .Vav, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav]
  ]
theorem v2_65_pair : verseCount .Hebrew v2_65 = 67 ∧ verseTotal .Hebrew v2_65 = 5344 := ⟨rfl, rfl⟩

/-- Jeremiah 34:12 (Pym 30, 1303). -/
def v2_66 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_66_pair : verseCount .Hebrew v2_66 = 30 ∧ verseTotal .Hebrew v2_66 = 1303 := ⟨rfl, rfl⟩

/-- Jeremiah 34:13 (Pym 74, 5259). -/
def v2_67 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Resh, .Tav, .Yod],
    [.Bet, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Vav, .Tsadi, .Alef, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_67_pair : verseCount .Hebrew v2_67 = 74 ∧ verseTotal .Hebrew v2_67 = 5259 := ⟨rfl, rfl⟩

/-- Jeremiah 34:14 (Pym 92, 7540). -/
def v2_68 : VerseOf .Hebrew := [
    [.Mem, .Qof, .TsadiFinal],
    [.Shin, .Bet, .Ayin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Tav, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.He, .Ayin, .Bet, .Resh, .Yod],
    [.Alef, .Shin, .Resh],
    [.Yod, .Mem, .Kaf, .Resh],
    [.Lamed, .KafFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .KafFinal],
    [.Shin, .Shin],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Vav],
    [.Het, .Pe, .Shin, .Yod],
    [.Mem, .Ayin, .Mem, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal]
  ]
theorem v2_68_pair : verseCount .Hebrew v2_68 = 92 ∧ verseTotal .Hebrew v2_68 = 7540 := ⟨rfl, rfl⟩

/-- Jeremiah 34:15 (Pym 76, 7965). -/
def v2_69 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Vav, .Tav, .Kaf, .Resh, .Tav, .Vav],
    [.Bet, .Resh, .Yod, .Tav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Qof, .Resh, .Alef],
    [.Shin, .Mem, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav]
  ]
theorem v2_69_pair : verseCount .Hebrew v2_69 = 76 ∧ verseTotal .Hebrew v2_69 = 7965 := ⟨rfl, rfl⟩

/-- Jeremiah 34:16 (Pym 89, 9884). -/
def v2_70 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Vav, .Tav, .Het, .Lamed, .Lamed, .Vav],
    [.Alef, .Tav],
    [.Shin, .Mem, .Yod],
    [.Vav, .Tav, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Tav],
    [.Shin, .Pe, .Het, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Het, .Pe, .Shin, .Yod, .MemFinal],
    [.Lamed, .Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Tav, .Kaf, .Bet, .Shin, .Vav],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .He, .Yod, .Vav, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Pe, .Het, .Vav, .Tav]
  ]
theorem v2_70_pair : verseCount .Hebrew v2_70 = 89 ∧ verseTotal .Hebrew v2_70 = 9884 := ⟨rfl, rfl⟩

/-- Jeremiah 34:17 (Pym 117, 7682). -/
def v2_71 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.He, .Nun, .Nun, .Yod],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Dalet, .Resh, .Vav, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Vav, .Alef, .Lamed],
    [.He, .Resh, .Ayin, .Bet],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Zayin, .Vav, .Ayin, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Mem, .Mem, .Lamed, .Kaf, .Vav, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_71_pair : verseCount .Hebrew v2_71 = 117 ∧ verseTotal .Hebrew v2_71 = 7682 := ⟨rfl, rfl⟩

/-- Jeremiah 34:18 (Pym 87, 8876). -/
def v2_72 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Bet, .Resh, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Bet, .Resh, .Yod, .Tav],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Ayin, .Gimel, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Resh, .Tav, .Vav],
    [.Lamed, .Shin, .Nun, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Bet, .Resh, .Vav],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Tav, .Resh, .Yod, .Vav]
  ]
theorem v2_72_pair : verseCount .Hebrew v2_72 = 87 ∧ verseTotal .Hebrew v2_72 = 8876 := ⟨rfl, rfl⟩

/-- Jeremiah 34:19 (Pym 57, 3724). -/
def v2_73 : VerseOf .Hebrew := [
    [.Shin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Resh, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Samekh, .Resh, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Ayin, .Bet, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .NunFinal],
    [.Bet, .Tav, .Resh, .Yod],
    [.He, .Ayin, .Gimel, .Lamed]
  ]
theorem v2_73_pair : verseCount .Hebrew v2_73 = 57 ∧ verseTotal .Hebrew v2_73 = 3724 := ⟨rfl, rfl⟩

/-- Jeremiah 34:20 (Pym 65, 4770). -/
def v2_74 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Nun, .Bet, .Lamed, .Tav, .MemFinal],
    [.Lamed, .Mem, .Alef, .Kaf, .Lamed],
    [.Lamed, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Bet, .He, .Mem, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_74_pair : verseCount .Hebrew v2_74 = 65 ∧ verseTotal .Hebrew v2_74 = 4770 := ⟨rfl, rfl⟩

/-- Jeremiah 34:21 (Pym 73, 3703). -/
def v2_75 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod, .Vav],
    [.Alef, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Het, .Yod, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.He, .Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_75_pair : verseCount .Hebrew v2_75 = 73 ∧ verseTotal .Hebrew v2_75 = 3703 := ⟨rfl, rfl⟩

/-- Jeremiah 34:22 (Pym 81, 5051). -/
def v2_76 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Tsadi, .Vav, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Lamed, .Kaf, .Dalet, .Vav, .He],
    [.Vav, .Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav, .NunFinal],
    [.Shin, .Mem, .Mem, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Shin, .Bet]
  ]
theorem v2_76_pair : verseCount .Hebrew v2_76 = 81 ∧ verseTotal .Hebrew v2_76 = 5051 := ⟨rfl, rfl⟩

/-- Jeremiah 35:1 (Pym 56, 2519). -/
def v2_77 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Mem, .Yod],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_77_pair : verseCount .Hebrew v2_77 = 56 ∧ verseTotal .Hebrew v2_77 = 2519 := ⟨rfl, rfl⟩

/-- Jeremiah 35:2 (Pym 62, 5277). -/
def v2_78 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Vav, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Alef, .Het, .Tav],
    [.He, .Lamed, .Shin, .Kaf, .Vav, .Tav],
    [.Vav, .He, .Shin, .Qof, .Yod, .Tav],
    [.Alef, .Vav, .Tav, .MemFinal],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v2_78_pair : verseCount .Hebrew v2_78 = 62 ∧ verseTotal .Hebrew v2_78 = 5277 := ⟨rfl, rfl⟩

/-- Jeremiah 35:3 (Pym 58, 3242). -/
def v2_79 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Qof, .Het],
    [.Alef, .Tav],
    [.Yod, .Alef, .Zayin, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Het, .Bet, .Tsadi, .Nun, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Alef, .Het, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .Kaf, .Bet, .Yod, .MemFinal]
  ]
theorem v2_79_pair : verseCount .Hebrew v2_79 = 58 ∧ verseTotal .Hebrew v2_79 = 3242 := ⟨rfl, rfl⟩

/-- Jeremiah 35:4 (Pym 88, 7288). -/
def v2_80 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Bet, .Alef],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Lamed, .Shin, .Kaf, .Tav],
    [.Bet, .Nun, .Yod],
    [.Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Yod, .Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Alef, .Yod, .Shin],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Lamed],
    [.Lamed, .Shin, .Kaf, .Tav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Lamed, .Shin, .Kaf, .Tav],
    [.Mem, .Ayin, .Shin, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .MemFinal],
    [.Shin, .Mem, .Resh],
    [.He, .Samekh, .PeFinal]
  ]
theorem v2_80_pair : verseCount .Hebrew v2_80 = 88 ∧ verseTotal .Hebrew v2_80 = 7288 := ⟨rfl, rfl⟩

/-- Jeremiah 35:5 (Pym 53, 3295). -/
def v2_81 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Bet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.He, .Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Gimel, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Kaf, .Samekh, .Vav, .Tav],
    [.Vav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Shin, .Tav, .Vav],
    [.Yod, .Yod, .NunFinal]
  ]
theorem v2_81_pair : verseCount .Hebrew v2_81 = 53 ∧ verseTotal .Hebrew v2_81 = 3295 := ⟨rfl, rfl⟩

/-- Jeremiah 35:6 (Pym 68, 4098). -/
def v2_82 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Tav, .He],
    [.Yod, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Tsadi, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Tav, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Kaf, .MemFinal],
    [.Ayin, .Dalet],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_82_pair : verseCount .Hebrew v2_82 = 68 ∧ verseTotal .Hebrew v2_82 = 4098 := ⟨rfl, rfl⟩

/-- Jeremiah 35:7 (Pym 98, 6635). -/
def v2_83 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Yod, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Nun, .Vav],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Lamed, .Alef],
    [.Tav, .Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Kaf, .Resh, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tet, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Tav, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Het, .Yod, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Gimel, .Resh, .Yod, .MemFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_83_pair : verseCount .Hebrew v2_83 = 98 ∧ verseTotal .Hebrew v2_83 = 6635 := ⟨rfl, rfl⟩

/-- Jeremiah 35:8 (Pym 76, 4744). -/
def v2_84 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Tav, .Vav, .Tav],
    [.Yod, .Yod, .NunFinal],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Nun, .Shin, .Yod, .Nun, .Vav],
    [.Bet, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Nun, .Vav]
  ]
theorem v2_84_pair : verseCount .Hebrew v2_84 = 76 ∧ verseTotal .Hebrew v2_84 = 4744 := ⟨rfl, rfl⟩

/-- Jeremiah 35:9 (Pym 41, 3187). -/
def v2_85 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Bet, .Nun, .Vav, .Tav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Shin, .Bet, .Tav, .Nun, .Vav],
    [.Vav, .Kaf, .Resh, .MemFinal],
    [.Vav, .Shin, .Dalet, .He],
    [.Vav, .Zayin, .Resh, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Nun, .Vav]
  ]
theorem v2_85_pair : verseCount .Hebrew v2_85 = 41 ∧ verseTotal .Hebrew v2_85 = 3187 := ⟨rfl, rfl⟩

/-- Jeremiah 35:10 (Pym 39, 2202). -/
def v2_86 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Bet],
    [.Bet, .Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Mem, .Ayin],
    [.Vav, .Nun, .Ayin, .Shin],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .Nun, .Vav],
    [.Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Alef, .Bet, .Yod, .Nun, .Vav]
  ]
theorem v2_86_pair : verseCount .Hebrew v2_86 = 39 ∧ verseTotal .Hebrew v2_86 = 2202 := ⟨rfl, rfl⟩

/-- Jeremiah 35:11 (Pym 84, 4548). -/
def v2_87 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Ayin, .Lamed, .Vav, .Tav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Nun, .Alef, .Mem, .Resh],
    [.Bet, .Alef, .Vav],
    [.Vav, .Nun, .Bet, .Vav, .Alef],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Pe, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Alef, .Resh, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_87_pair : verseCount .Hebrew v2_87 = 84 ∧ verseTotal .Hebrew v2_87 = 4548 := ⟨rfl, rfl⟩

/-- Jeremiah 35:12 (Pym 23, 836). -/
def v2_88 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_88_pair : verseCount .Hebrew v2_88 = 23 ∧ verseTotal .Hebrew v2_88 = 836 := ⟨rfl, rfl⟩

/-- Jeremiah 35:13 (Pym 82, 5067). -/
def v2_89 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Lamed, .Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.Tav, .Qof, .Het, .Vav],
    [.Mem, .Vav, .Samekh, .Resh],
    [.Lamed, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_89_pair : verseCount .Hebrew v2_89 = 82 ∧ verseTotal .Hebrew v2_89 = 5067 := ⟨rfl, rfl⟩

/-- Jeremiah 35:14 (Pym 111, 8483). -/
def v2_90 : VerseOf .Hebrew := [
    [.He, .Vav, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Tav, .Vav, .Tav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Tav, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.He, .Shin, .Kaf, .MemFinal],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_90_pair : verseCount .Hebrew v2_90 = 111 ∧ verseTotal .Hebrew v2_90 = 8483 := ⟨rfl, rfl⟩

/-- Jeremiah 35:15 (Pym 149, 9100). -/
def v2_91 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Alef, .Yod, .MemFinal],
    [.He, .Shin, .Kaf, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Shin, .Bet, .Vav],
    [.Nun, .Alef],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .He, .Yod, .Tet, .Yod, .Bet, .Vav],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Lamed, .Kaf, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Lamed, .Ayin, .Bet, .Dalet, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Alef, .Lamed],
    [.He, .Alef, .Dalet, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_91_pair : verseCount .Hebrew v2_91 = 149 ∧ verseTotal .Hebrew v2_91 = 9100 := ⟨rfl, rfl⟩

/-- Jeremiah 35:16 (Pym 54, 2862). -/
def v2_92 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Qof, .Yod, .Mem, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .He, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_92_pair : verseCount .Hebrew v2_92 = 54 ∧ verseTotal .Hebrew v2_92 = 2862 := ⟨rfl, rfl⟩

/-- Jeremiah 35:17 (Pym 116, 6588). -/
def v2_93 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Ayin, .NunFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Alef, .Qof, .Resh, .Alef],
    [.Lamed, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Nun, .Vav]
  ]
theorem v2_93_pair : verseCount .Hebrew v2_93 = 116 ∧ verseTotal .Hebrew v2_93 = 6588 := ⟨rfl, rfl⟩

/-- Jeremiah 35:18 (Pym 105, 8752). -/
def v2_94 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Bet, .Yod, .Tav],
    [.He, .Resh, .Kaf, .Bet, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Yod, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav],
    [.Yod, .He, .Vav, .Nun, .Dalet, .Bet],
    [.Alef, .Bet, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Shin, .Mem, .Resh, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Mem, .Tsadi, .Vav, .Tav, .Yod, .Vav],
    [.Vav, .Tav, .Ayin, .Shin, .Vav],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_94_pair : verseCount .Hebrew v2_94 = 105 ∧ verseTotal .Hebrew v2_94 = 8752 := ⟨rfl, rfl⟩

/-- Jeremiah 35:19 (Pym 60, 3265). -/
def v2_95 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Yod, .Vav, .Nun, .Dalet, .Bet],
    [.Bet, .NunFinal],
    [.Resh, .Kaf, .Bet],
    [.Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v2_95_pair : verseCount .Hebrew v2_95 = 60 ∧ verseTotal .Hebrew v2_95 = 3265 := ⟨rfl, rfl⟩

/-- Jeremiah 36:1 (Pym 67, 3078). -/
def v2_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_96_pair : verseCount .Hebrew v2_96 = 67 ∧ verseTotal .Hebrew v2_96 = 3078 := ⟨rfl, rfl⟩

/-- Jeremiah 36:2 (Pym 100, 6095). -/
def v2_97 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Gimel, .Lamed, .Tav],
    [.Samekh, .Pe, .Resh],
    [.Vav, .Kaf, .Tav, .Bet, .Tav],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Mem, .Yod, .Vav, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Mem, .Yod, .Mem, .Yod],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Vav, .Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_97_pair : verseCount .Hebrew v2_97 = 100 ∧ verseTotal .Hebrew v2_97 = 6095 := ⟨rfl, rfl⟩

/-- Jeremiah 36:3 (Pym 82, 5998). -/
def v2_98 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Het, .Shin, .Bet],
    [.Lamed, .Ayin, .Shin, .Vav, .Tav],
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Vav, .Samekh, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Tav, .MemFinal]
  ]
theorem v2_98_pair : verseCount .Hebrew v2_98 = 82 ∧ verseTotal .Hebrew v2_98 = 5998 := ⟨rfl, rfl⟩

/-- Jeremiah 36:4 (Pym 72, 4961). -/
def v2_99 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Mem, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.Mem, .Gimel, .Lamed, .Tav],
    [.Samekh, .Pe, .Resh]
  ]
theorem v2_99_pair : verseCount .Hebrew v2_99 = 72 ∧ verseTotal .Hebrew v2_99 = 4961 := ⟨rfl, rfl⟩

/-- Jeremiah 36:5 (Pym 45, 2280). -/
def v2_100 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .He],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Alef, .Vav, .Kaf, .Lamed],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_100_pair : verseCount .Hebrew v2_100 = 45 ∧ verseTotal .Hebrew v2_100 = 2280 := ⟨rfl, rfl⟩

/-- Jeremiah 36:6 (Pym 90, 5878). -/
def v2_101 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .Tav],
    [.Alef, .Tav, .He],
    [.Vav, .Qof, .Resh, .Alef, .Tav],
    [.Bet, .Mem, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet, .Tav],
    [.Mem, .Pe, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Tsadi, .Vav, .MemFinal],
    [.Vav, .Gimel, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Yod, .He, .MemFinal],
    [.Tav, .Qof, .Resh, .Alef, .MemFinal]
  ]
theorem v2_101_pair : verseCount .Hebrew v2_101 = 90 ∧ verseTotal .Hebrew v2_101 = 5878 := ⟨rfl, rfl⟩

/-- Jeremiah 36:7 (Pym 69, 3955). -/
def v2_102 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .Yod],
    [.Tav, .Pe, .Lamed],
    [.Tav, .Het, .Nun, .Tav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Dalet, .Resh, .Kaf, .Vav],
    [.He, .Resh, .Ayin, .He],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.He, .Alef, .PeFinal],
    [.Vav, .He, .Het, .Mem, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_102_pair : verseCount .Hebrew v2_102 = 69 ∧ verseTotal .Hebrew v2_102 = 3955 := ⟨rfl, rfl⟩

/-- Jeremiah 36:8 (Pym 58, 3301). -/
def v2_103 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Shin],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He, .Vav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Qof, .Resh, .Alef],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_103_pair : verseCount .Hebrew v2_103 = 58 ∧ verseTotal .Hebrew v2_103 = 3301 := ⟨rfl, rfl⟩

/-- Jeremiah 36:9 (Pym 101, 5524). -/
def v2_104 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Het, .Mem, .Shin, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Tav, .Shin, .Ayin, .Yod],
    [.Qof, .Resh, .Alef, .Vav],
    [.Tsadi, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Mem, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_104_pair : verseCount .Hebrew v2_104 = 101 ∧ verseTotal .Hebrew v2_104 = 5524 := ⟨rfl, rfl⟩

/-- Jeremiah 36:10 (Pym 89, 6575). -/
def v2_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Lamed, .Shin, .Kaf, .Tav],
    [.Gimel, .Mem, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Ayin, .Lamed, .Yod, .Vav, .NunFinal],
    [.Pe, .Tav, .Het],
    [.Shin, .Ayin, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.He, .Het, .Dalet, .Shin],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_105_pair : verseCount .Hebrew v2_105 = 89 ∧ verseTotal .Hebrew v2_105 = 6575 := ⟨rfl, rfl⟩

/-- Jeremiah 36:11 (Pym 42, 2483). -/
def v2_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Gimel, .Mem, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh]
  ]
theorem v2_106_pair : verseCount .Hebrew v2_106 = 42 ∧ verseTotal .Hebrew v2_106 = 2483 := ⟨rfl, rfl⟩

/-- Jeremiah 36:12 (Pym 112, 7293). -/
def v2_107 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Lamed, .Shin, .Kaf, .Tav],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .He, .Nun, .He],
    [.Shin, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Mem, .Ayin, .Yod, .He, .Vav],
    [.Vav, .Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Bet, .NunFinal],
    [.Ayin, .Kaf, .Bet, .Vav, .Resh],
    [.Vav, .Gimel, .Mem, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod, .He, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_107_pair : verseCount .Hebrew v2_107 = 112 ∧ verseTotal .Hebrew v2_107 = 7293 := ⟨rfl, rfl⟩

/-- Jeremiah 36:13 (Pym 48, 2860). -/
def v2_108 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Kaf, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Resh, .Alef],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .Samekh, .Pe, .Resh],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_108_pair : verseCount .Hebrew v2_108 = 48 ∧ verseTotal .Hebrew v2_108 = 2860 := ⟨rfl, rfl⟩

/-- Jeremiah 36:14 (Pym 120, 6353). -/
def v2_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Kaf, .Vav, .Shin, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Qof, .Resh, .Alef, .Tav],
    [.Bet, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Ayin, .MemFinal],
    [.Qof, .Het, .Nun, .He],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Vav, .Lamed, .KafFinal],
    [.Vav, .Yod, .Qof, .Het],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_109_pair : verseCount .Hebrew v2_109 = 120 ∧ verseTotal .Hebrew v2_109 = 6353 := ⟨rfl, rfl⟩

/-- Jeremiah 36:15 (Pym 43, 1811). -/
def v2_110 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Shin, .Bet],
    [.Nun, .Alef],
    [.Vav, .Qof, .Resh, .Alef, .Nun, .He],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Nun, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_110_pair : verseCount .Hebrew v2_110 = 43 ∧ verseTotal .Hebrew v2_110 = 1811 := ⟨rfl, rfl⟩

/-- Jeremiah 36:16 (Pym 70, 3418). -/
def v2_111 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Shin, .Mem, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Pe, .Het, .Dalet, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Gimel, .Yod, .Dalet],
    [.Nun, .Gimel, .Yod, .Dalet],
    [.Lamed, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_111_pair : verseCount .Hebrew v2_111 = 70 ∧ verseTotal .Hebrew v2_111 = 3418 := ⟨rfl, rfl⟩

/-- Jeremiah 36:17 (Pym 48, 3134). -/
def v2_112 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Shin, .Alef, .Lamed, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Gimel, .Dalet],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Yod, .KafFinal],
    [.Kaf, .Tav, .Bet, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Mem, .Pe, .Yod, .Vav]
  ]
theorem v2_112_pair : verseCount .Hebrew v2_112 = 48 ∧ verseTotal .Hebrew v2_112 = 3134 := ⟨rfl, rfl⟩

/-- Jeremiah 36:18 (Pym 54, 2757). -/
def v2_113 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Lamed, .He, .MemFinal],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Mem, .Pe, .Yod, .Vav],
    [.Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Alef, .Nun, .Yod],
    [.Kaf, .Tav, .Bet],
    [.Ayin, .Lamed],
    [.He, .Samekh, .Pe, .Resh],
    [.Bet, .Dalet, .Yod, .Vav]
  ]
theorem v2_113_pair : verseCount .Hebrew v2_113 = 54 ∧ verseTotal .Hebrew v2_113 = 2757 := ⟨rfl, rfl⟩

/-- Jeremiah 36:19 (Pym 49, 3444). -/
def v2_114 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Lamed, .KafFinal],
    [.He, .Samekh, .Tav, .Resh],
    [.Alef, .Tav, .He],
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Ayin],
    [.Alef, .Yod, .Pe, .He],
    [.Alef, .Tav, .MemFinal]
  ]
theorem v2_114_pair : verseCount .Hebrew v2_114 = 49 ∧ verseTotal .Hebrew v2_114 = 3444 := ⟨rfl, rfl⟩

/-- Jeremiah 36:20 (Pym 68, 3603). -/
def v2_115 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Het, .Tsadi, .Resh, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Pe, .Qof, .Dalet, .Vav],
    [.Bet, .Lamed, .Shin, .Kaf, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal]
  ]
theorem v2_115_pair : verseCount .Hebrew v2_115 = 68 ∧ verseTotal .Hebrew v2_115 = 3603 := ⟨rfl, rfl⟩

/-- Jeremiah 36:21 (Pym 93, 5229). -/
def v2_116 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Vav, .Yod, .Qof, .Het, .He],
    [.Mem, .Lamed, .Shin, .Kaf, .Tav],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Qof, .Resh, .Alef, .He],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.Bet, .Alef, .Zayin, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Bet, .Alef, .Zayin, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_116_pair : verseCount .Hebrew v2_116 = 93 ∧ verseTotal .Hebrew v2_116 = 5229 := ⟨rfl, rfl⟩

/-- Jeremiah 36:22 (Pym 42, 3542). -/
def v2_117 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Yod, .Tav],
    [.He, .Het, .Resh, .PeFinal],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Tav, .Shin, .Yod, .Ayin, .Yod],
    [.Vav, .Alef, .Tav],
    [.He, .Alef, .Het],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Mem, .Bet, .Ayin, .Resh, .Tav]
  ]
theorem v2_117_pair : verseCount .Hebrew v2_117 = 42 ∧ verseTotal .Hebrew v2_117 = 3542 := ⟨rfl, rfl⟩

/-- Jeremiah 36:23 (Pym 83, 6461). -/
def v2_118 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Qof, .Resh, .Vav, .Alef],
    [.Yod, .He, .Vav, .Dalet, .Yod],
    [.Shin, .Lamed, .Shin],
    [.Dalet, .Lamed, .Tav, .Vav, .Tav],
    [.Vav, .Alef, .Resh, .Bet, .Ayin, .He],
    [.Yod, .Qof, .Resh, .Ayin, .He],
    [.Bet, .Tav, .Ayin, .Resh],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .He, .Shin, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Alef, .Lamed],
    [.He, .Alef, .Het],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Ayin, .Lamed],
    [.He, .Alef, .Shin],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.He, .Alef, .Het]
  ]
theorem v2_118_pair : verseCount .Hebrew v2_118 = 83 ∧ verseTotal .Hebrew v2_118 = 6461 := ⟨rfl, rfl⟩

/-- Jeremiah 36:24 (Pym 54, 2474). -/
def v2_119 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Pe, .Het, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Qof, .Resh, .Ayin, .Vav],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Yod, .He, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.He, .Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_119_pair : verseCount .Hebrew v2_119 = 54 ∧ verseTotal .Hebrew v2_119 = 2474 := ⟨rfl, rfl⟩

/-- Jeremiah 36:25 (Pym 56, 3236). -/
def v2_120 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Alef, .Lamed, .Nun, .Tav, .NunFinal],
    [.Vav, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Gimel, .Mem, .Resh, .Yod, .He, .Vav],
    [.He, .Pe, .Gimel, .Ayin, .Vav],
    [.Bet, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Resh, .PeFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_120_pair : verseCount .Hebrew v2_120 = 56 ∧ verseTotal .Hebrew v2_120 = 3236 := ⟨rfl, rfl⟩

/-- Jeremiah 36:26 (Pym 93, 6304). -/
def v2_121 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Yod, .Resh, .Het, .Mem, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Shin, .Resh, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Yod, .Alef, .Lamed],
    [.Vav, .Alef, .Tav],
    [.Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Ayin, .Bet, .Dalet, .Alef, .Lamed],
    [.Lamed, .Qof, .Het, .Tav],
    [.Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Yod, .Samekh, .Tav, .Resh, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_121_pair : verseCount .Hebrew v2_121 = 93 ∧ verseTotal .Hebrew v2_121 = 6304 := ⟨rfl, rfl⟩

/-- Jeremiah 36:27 (Pym 69, 4434). -/
def v2_122 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Het, .Resh, .Yod],
    [.Shin, .Resh, .PeFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Kaf, .Tav, .Bet],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Mem, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_122_pair : verseCount .Hebrew v2_122 = 69 ∧ verseTotal .Hebrew v2_122 = 4434 := ⟨rfl, rfl⟩

/-- Jeremiah 36:28 (Pym 80, 5662). -/
def v2_123 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Bet],
    [.Qof, .Het],
    [.Lamed, .KafFinal],
    [.Mem, .Gimel, .Lamed, .He],
    [.Alef, .Het, .Resh, .Tav],
    [.Vav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Resh, .Alef, .Shin, .Nun, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Ayin, .Lamed],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Resh, .Alef, .Shin, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_123_pair : verseCount .Hebrew v2_123 = 80 ∧ verseTotal .Hebrew v2_123 = 5662 := ⟨rfl, rfl⟩

/-- Jeremiah 36:29 (Pym 115, 8168). -/
def v2_124 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .He],
    [.Shin, .Resh, .Pe, .Tav],
    [.Alef, .Tav],
    [.He, .Mem, .Gimel, .Lamed, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Kaf, .Tav, .Bet, .Tav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Bet, .Alef],
    [.Yod, .Bet, .Vav, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .He, .Shin, .Het, .Yod, .Tav],
    [.Alef, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .He, .Shin, .Bet, .Yod, .Tav],
    [.Mem, .Mem, .Nun, .He],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Bet, .He, .Mem, .He]
  ]
theorem v2_124_pair : verseCount .Hebrew v2_124 = 115 ∧ verseTotal .Hebrew v2_124 = 8168 := ⟨rfl, rfl⟩

/-- Jeremiah 36:30 (Pym 82, 3826). -/
def v2_125 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .Vav],
    [.Yod, .Vav, .Shin, .Bet],
    [.Ayin, .Lamed],
    [.Kaf, .Samekh, .Alef],
    [.Dalet, .Vav, .Dalet],
    [.Vav, .Nun, .Bet, .Lamed, .Tav, .Vav],
    [.Tav, .He, .Yod, .He],
    [.Mem, .Shin, .Lamed, .Kaf, .Tav],
    [.Lamed, .Het, .Resh, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Qof, .Resh, .Het],
    [.Bet, .Lamed, .Yod, .Lamed, .He]
  ]
theorem v2_125_pair : verseCount .Hebrew v2_125 = 82 ∧ verseTotal .Hebrew v2_125 = 3826 := ⟨rfl, rfl⟩

/-- Jeremiah 36:31 (Pym 94, 6228). -/
def v2_126 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .MemFinal],
    [.Vav, .He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v2_126_pair : verseCount .Hebrew v2_126 = 94 ∧ verseTotal .Hebrew v2_126 = 6228 := ⟨rfl, rfl⟩

/-- Jeremiah 36:32 (Pym 120, 7166). -/
def v2_127 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Qof, .Het],
    [.Mem, .Gimel, .Lamed, .He],
    [.Alef, .Het, .Resh, .Tav],
    [.Vav, .Yod, .Tav, .Nun, .He],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He, .Vav],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod, .He],
    [.Mem, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.He, .Samekh, .Pe, .Resh],
    [.Alef, .Shin, .Resh],
    [.Shin, .Resh, .PeFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Nun, .Vav, .Samekh, .PeFinal],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Kaf, .He, .Mem, .He]
  ]
theorem v2_127_pair : verseCount .Hebrew v2_127 = 120 ∧ verseTotal .Hebrew v2_127 = 7166 := ⟨rfl, rfl⟩

/-- Jeremiah 37:1 (Pym 71, 3553). -/
def v2_128 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Lamed, .KafFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Tav, .Het, .Tav],
    [.Kaf, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .Lamed, .Yod, .KafFinal],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_128_pair : verseCount .Hebrew v2_128 = 71 ∧ verseTotal .Hebrew v2_128 = 3553 := ⟨rfl, rfl⟩

/-- Jeremiah 37:2 (Pym 52, 2304). -/
def v2_129 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef]
  ]
theorem v2_129_pair : verseCount .Hebrew v2_129 = 52 ∧ verseTotal .Hebrew v2_129 = 2304 := ⟨rfl, rfl⟩

/-- Jeremiah 37:3 (Pym 90, 4306). -/
def v2_130 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .He],
    [.Vav, .Alef, .Tav],
    [.Tsadi, .Pe, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Mem, .Ayin, .Shin, .Yod, .He],
    [.He, .Kaf, .He, .NunFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Tav, .Pe, .Lamed, .Lamed],
    [.Nun, .Alef],
    [.Bet, .Ayin, .Dalet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_130_pair : verseCount .Hebrew v2_130 = 90 ∧ verseTotal .Hebrew v2_130 = 4306 := ⟨rfl, rfl⟩

/-- Jeremiah 37:4 (Pym 38, 2358). -/
def v2_131 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Alef],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Yod, .Alef]
  ]
theorem v2_131_pair : verseCount .Hebrew v2_131 = 38 ∧ verseTotal .Hebrew v2_131 = 2358 := ⟨rfl, rfl⟩

/-- Jeremiah 37:5 (Pym 62, 4471). -/
def v2_132 : VerseOf .Hebrew := [
    [.Vav, .Het, .Yod, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav],
    [.Shin, .Mem, .Ayin, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_132_pair : verseCount .Hebrew v2_132 = 62 ∧ verseTotal .Hebrew v2_132 = 4471 := ⟨rfl, rfl⟩

/-- Jeremiah 37:6 (Pym 28, 904). -/
def v2_133 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_133_pair : verseCount .Hebrew v2_133 = 28 ∧ verseTotal .Hebrew v2_133 = 904 := ⟨rfl, rfl⟩

/-- Jeremiah 37:7 (Pym 86, 5121). -/
def v2_134 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Shin, .Lamed, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Lamed, .Dalet, .Resh, .Shin, .Nun, .Yod],
    [.He, .Nun, .He],
    [.Het, .Yod, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.He, .Yod, .Tsadi, .Alef],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Ayin, .Zayin, .Resh, .He],
    [.Shin, .Bet],
    [.Lamed, .Alef, .Resh, .Tsadi, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_134_pair : verseCount .Hebrew v2_134 = 86 ∧ verseTotal .Hebrew v2_134 = 5121 := ⟨rfl, rfl⟩

/-- Jeremiah 37:8 (Pym 39, 2590). -/
def v2_135 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Nun, .Lamed, .Het, .Mem, .Vav],
    [.Ayin, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Lamed, .Kaf, .Dalet, .He],
    [.Vav, .Shin, .Resh, .Pe, .He],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_135_pair : verseCount .Hebrew v2_135 = 39 ∧ verseTotal .Hebrew v2_135 = 2590 := ⟨rfl, rfl⟩

/-- Jeremiah 37:9 (Pym 53, 3034). -/
def v2_136 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Alef, .Vav],
    [.Nun, .Pe, .Shin, .Tav, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Lamed, .KafFinal],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .Nun, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Lamed, .Kaf, .Vav]
  ]
theorem v2_136_pair : verseCount .Hebrew v2_136 = 53 ∧ verseTotal .Hebrew v2_136 = 3034 := ⟨rfl, rfl⟩

/-- Jeremiah 37:10 (Pym 80, 5573). -/
def v2_137 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.He, .Kaf, .Yod, .Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.He, .Nun, .Lamed, .Het, .Mem, .Yod, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Dalet, .Qof, .Resh, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Bet, .Alef, .He, .Lamed, .Vav],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Shin, .Resh, .Pe, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_137_pair : verseCount .Hebrew v2_137 = 80 ∧ verseTotal .Hebrew v2_137 = 5573 := ⟨rfl, rfl⟩

/-- Jeremiah 37:11 (Pym 39, 2275). -/
def v2_138 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Bet, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.Het, .Yod, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Mem, .Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Yod, .Lamed],
    [.Pe, .Resh, .Ayin, .He]
  ]
theorem v2_138_pair : verseCount .Hebrew v2_138 = 39 ∧ verseTotal .Hebrew v2_138 = 2275 := ⟨rfl, rfl⟩

/-- Jeremiah 37:12 (Pym 43, 3018). -/
def v2_139 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Lamed, .Het, .Lamed, .Qof],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_139_pair : verseCount .Hebrew v2_139 = 43 ∧ verseTotal .Hebrew v2_139 = 3018 := ⟨rfl, rfl⟩

/-- Jeremiah 37:13 (Pym 86, 5782). -/
def v2_140 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Vav, .Alef],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal],
    [.Vav, .Shin, .MemFinal],
    [.Bet, .Ayin, .Lamed],
    [.Pe, .Qof, .Dalet, .Tav],
    [.Vav, .Shin, .Mem, .Vav],
    [.Yod, .Resh, .Alef, .Yod, .Yod, .He],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .He],
    [.Bet, .NunFinal],
    [.Het, .Nun, .Nun, .Yod, .He],
    [.Vav, .Yod, .Tav, .Pe, .Shin],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Tav, .He],
    [.Nun, .Pe, .Lamed]
  ]
theorem v2_140_pair : verseCount .Hebrew v2_140 = 86 ∧ verseTotal .Hebrew v2_140 = 5782 := ⟨rfl, rfl⟩

/-- Jeremiah 37:14 (Pym 71, 4303). -/
def v2_141 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Shin, .Qof, .Resh],
    [.Alef, .Yod, .Nun, .Nun, .Yod],
    [.Nun, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Tav, .Pe, .Shin],
    [.Yod, .Resh, .Alef, .Yod, .Yod, .He],
    [.Bet, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal]
  ]
theorem v2_141_pair : verseCount .Hebrew v2_141 = 71 ∧ verseTotal .Hebrew v2_141 = 4303 := ⟨rfl, rfl⟩

/-- Jeremiah 37:15 (Pym 72, 5860). -/
def v2_142 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tsadi, .Pe, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .He, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Nun, .Tav, .Nun, .Vav],
    [.Alef, .Vav, .Tav, .Vav],
    [.Bet, .Yod, .Tav],
    [.He, .Alef, .Samekh, .Vav, .Resh],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Vav],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Alef]
  ]
theorem v2_142_pair : verseCount .Hebrew v2_142 = 72 ∧ verseTotal .Hebrew v2_142 = 5860 := ⟨rfl, rfl⟩

/-- Jeremiah 37:16 (Pym 48, 2757). -/
def v2_143 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Alef, .Lamed],
    [.He, .Het, .Nun, .Yod, .Vav, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v2_143_pair : verseCount .Hebrew v2_143 = 48 ∧ verseTotal .Hebrew v2_143 = 2757 := ⟨rfl, rfl⟩

/-- Jeremiah 37:17 (Pym 90, 5714). -/
def v2_144 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Qof, .Het, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .He, .Vav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Yod, .Tav, .Vav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Yod, .Shin],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Yod, .Shin],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Nun, .Tav, .NunFinal]
  ]
theorem v2_144_pair : verseCount .Hebrew v2_144 = 90 ∧ verseTotal .Hebrew v2_144 = 5714 := ⟨rfl, rfl⟩

/-- Jeremiah 37:18 (Pym 65, 3533). -/
def v2_145 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .He],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Vav, .Lamed, .Ayin, .Bet, .Dalet, .Yod, .KafFinal],
    [.Vav, .Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Tav, .MemFinal],
    [.Alef, .Vav, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Bet, .Yod, .Tav],
    [.He, .Kaf, .Lamed, .Alef]
  ]
theorem v2_145_pair : verseCount .Hebrew v2_145 = 65 ∧ verseTotal .Hebrew v2_145 = 3533 := ⟨rfl, rfl⟩

/-- Jeremiah 37:19 (Pym 52, 2230). -/
def v2_146 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Vav],
    [.Nun, .Bet, .Yod, .Alef, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Bet, .Alef, .Vav],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav]
  ]
theorem v2_146_pair : verseCount .Hebrew v2_146 = 52 ∧ verseTotal .Hebrew v2_146 = 2230 := ⟨rfl, rfl⟩

/-- Jeremiah 37:20 (Pym 62, 5622). -/
def v2_147 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tav, .Pe, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Het, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Bet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.He, .Samekh, .Pe, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Mem, .Vav, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v2_147_pair : verseCount .Hebrew v2_147 = 62 ∧ verseTotal .Hebrew v2_147 = 5622 := ⟨rfl, rfl⟩

/-- Jeremiah 37:21 (Pym 98, 5260). -/
def v2_148 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Pe, .Qof, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Kaf, .Kaf, .Resh],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Yod, .Vav, .MemFinal],
    [.Mem, .Het, .Vav, .TsadiFinal],
    [.He, .Alef, .Pe, .Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Lamed, .Het, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He]
  ]
theorem v2_148_pair : verseCount .Hebrew v2_148 = 98 ∧ verseTotal .Hebrew v2_148 = 5260 := ⟨rfl, rfl⟩

/-- Jeremiah 38:1 (Pym 87, 5501). -/
def v2_149 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Bet, .NunFinal],
    [.Mem, .Tav, .NunFinal],
    [.Vav, .Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Pe, .Shin, .Het, .Vav, .Resh],
    [.Vav, .Yod, .Vav, .Kaf, .Lamed],
    [.Bet, .NunFinal],
    [.Shin, .Lamed, .Mem, .Yod, .He, .Vav],
    [.Vav, .Pe, .Shin, .Het, .Vav, .Resh],
    [.Bet, .NunFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_149_pair : verseCount .Hebrew v2_149 = 87 ∧ verseTotal .Hebrew v2_149 = 5501 := ⟨rfl, rfl⟩

/-- Jeremiah 38:2 (Pym 73, 4327). -/
def v2_150 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Yod, .Shin, .Bet],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Yod, .Mem, .Vav, .Tav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Yod, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Yod, .Het, .Yod, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Vav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Vav, .Het, .Yod]
  ]
theorem v2_150_pair : verseCount .Hebrew v2_150 = 73 ∧ verseTotal .Hebrew v2_150 = 4327 := ⟨rfl, rfl⟩

/-- Jeremiah 38:3 (Pym 42, 2648). -/
def v2_151 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Tav, .NunFinal],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.Het, .Yod, .Lamed],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Lamed, .Kaf, .Dalet, .He]
  ]
theorem v2_151_pair : verseCount .Hebrew v2_151 = 42 ∧ verseTotal .Hebrew v2_151 = 2648 := ⟨rfl, rfl⟩

/-- Jeremiah 38:4 (Pym 141, 8091). -/
def v2_152 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Mem, .Tav],
    [.Nun, .Alef],
    [.Alef, .Tav],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Resh, .Pe, .Alef],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Dalet, .Yod],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .Zayin, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Dalet, .Resh, .Shin],
    [.Lamed, .Shin, .Lamed, .Vav, .MemFinal],
    [.Lamed, .Ayin, .MemFinal],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v2_152_pair : verseCount .Hebrew v2_152 = 141 ∧ verseTotal .Hebrew v2_152 = 8091 := ⟨rfl, rfl⟩

/-- Jeremiah 38:5 (Pym 46, 1634). -/
def v2_153 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.He, .Nun, .He],
    [.He, .Vav, .Alef],
    [.Bet, .Yod, .Dalet, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_153_pair : verseCount .Hebrew v2_153 = 46 ∧ verseTotal .Hebrew v2_153 = 1634 := ⟨rfl, rfl⟩

/-- Jeremiah 38:6 (Pym 105, 5131). -/
def v2_154 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Kaf, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Bet, .Bet, .Vav, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Tet, .Yod, .Tet],
    [.Vav, .Yod, .Tet, .Bet, .Ayin],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Tet, .Yod, .Tet]
  ]
theorem v2_154_pair : verseCount .Hebrew v2_154 = 105 ∧ verseTotal .Hebrew v2_154 = 5131 := ⟨rfl, rfl⟩

/-- Jeremiah 38:7 (Pym 73, 4696). -/
def v2_155 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Alef, .Yod, .Shin],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Vav, .He, .Vav, .Alef],
    [.Bet, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .He, .Mem, .Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Nun, .Yod, .Mem, .NunFinal]
  ]
theorem v2_155_pair : verseCount .Hebrew v2_155 = 73 ∧ verseTotal .Hebrew v2_155 = 4696 := ⟨rfl, rfl⟩

/-- Jeremiah 38:8 (Pym 33, 1439). -/
def v2_156 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_156_pair : verseCount .Hebrew v2_156 = 33 ∧ verseTotal .Hebrew v2_156 = 1439 := ⟨rfl, rfl⟩

/-- Jeremiah 38:9 (Pym 94, 6375). -/
def v2_157 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.He, .Resh, .Ayin, .Vav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Yod, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Mem, .Tav],
    [.Tav, .Het, .Tav, .Yod, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.He, .Lamed, .Het, .MemFinal],
    [.Ayin, .Vav, .Dalet],
    [.Bet, .Ayin, .Yod, .Resh]
  ]
theorem v2_157_pair : verseCount .Hebrew v2_157 = 94 ∧ verseTotal .Hebrew v2_157 = 6375 := ⟨rfl, rfl⟩

/-- Jeremiah 38:10 (Pym 78, 4939). -/
def v2_158 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Mem, .Zayin, .He],
    [.Shin, .Lamed, .Shin, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Ayin, .Lamed, .Yod, .Tav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Mem, .NunFinal],
    [.He, .Bet, .Vav, .Resh],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav]
  ]
theorem v2_158_pair : verseCount .Hebrew v2_158 = 78 ∧ verseTotal .Hebrew v2_158 = 4939 := ⟨rfl, rfl⟩

/-- Jeremiah 38:11 (Pym 96, 5033). -/
def v2_159 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Alef, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Alef],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.He, .Alef, .Vav, .Tsadi, .Resh],
    [.Vav, .Yod, .Qof, .Het],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Lamed, .Vav, .Yod],
    [.He, .Samekh, .Het, .Bet, .Vav, .Tav],
    [.Vav, .Bet, .Lamed, .Vav, .Yod],
    [.Mem, .Lamed, .Het, .Yod, .MemFinal],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Vav, .Resh],
    [.Bet, .Het, .Bet, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_159_pair : verseCount .Hebrew v2_159 = 96 ∧ verseTotal .Hebrew v2_159 = 5033 := ⟨rfl, rfl⟩

/-- Jeremiah 38:12 (Pym 81, 5210). -/
def v2_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Shin, .Yod, .MemFinal],
    [.Nun, .Alef],
    [.Bet, .Lamed, .Vav, .Alef, .Yod],
    [.He, .Samekh, .Het, .Bet, .Vav, .Tav],
    [.Vav, .He, .Mem, .Lamed, .Het, .Yod, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Alef, .Tsadi, .Lamed, .Vav, .Tav],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Mem, .Tav, .Het, .Tav],
    [.Lamed, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Kaf, .NunFinal]
  ]
theorem v2_160_pair : verseCount .Hebrew v2_160 = 81 ∧ verseTotal .Hebrew v2_160 = 5210 := ⟨rfl, rfl⟩

/-- Jeremiah 38:13 (Pym 53, 3126). -/
def v2_161 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Shin, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Bet, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Mem, .NunFinal],
    [.He, .Bet, .Vav, .Resh],
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He]
  ]
theorem v2_161_pair : verseCount .Hebrew v2_161 = 53 ∧ verseTotal .Hebrew v2_161 = 3126 := ⟨rfl, rfl⟩

/-- Jeremiah 38:14 (Pym 101, 5733). -/
def v2_162 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Vav, .Yod, .Qof, .Het],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Vav, .Alef],
    [.He, .Shin, .Lamed, .Yod, .Shin, .Yod],
    [.Alef, .Shin, .Resh],
    [.Bet, .Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Shin, .Alef, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Yod],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_162_pair : verseCount .Hebrew v2_162 = 101 ∧ verseTotal .Hebrew v2_162 = 5733 := ⟨rfl, rfl⟩

/-- Jeremiah 38:15 (Pym 57, 3378). -/
def v2_163 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Kaf, .Yod],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal],
    [.He, .Lamed, .Vav, .Alef],
    [.He, .Mem, .Tav],
    [.Tav, .Mem, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Kaf, .Yod],
    [.Alef, .Yod, .Ayin, .Tsadi, .KafFinal],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_163_pair : verseCount .Hebrew v2_163 = 57 ∧ verseTotal .Hebrew v2_163 = 3378 := ⟨rfl, rfl⟩

/-- Jeremiah 38:16 (Pym 100, 7926). -/
def v2_164 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Lamed, .Nun, .Vav],
    [.Alef, .Tav],
    [.He, .Nun, .Pe, .Shin],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Yod, .Tav, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Tav, .Nun, .KafFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Mem, .Bet, .Qof, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_164_pair : verseCount .Hebrew v2_164 = 100 ∧ verseTotal .Hebrew v2_164 = 7926 := ⟨rfl, rfl⟩

/-- Jeremiah 38:17 (Pym 105, 7666). -/
def v2_165 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Yod, .Tsadi, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Het, .Yod, .Tav, .He],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Vav, .He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Het, .Yod, .Tav, .He],
    [.Alef, .Tav, .He],
    [.Vav, .Bet, .Yod, .Tav, .KafFinal]
  ]
theorem v2_165_pair : verseCount .Hebrew v2_165 = 105 ∧ verseTotal .Hebrew v2_165 = 7666 := ⟨rfl, rfl⟩

/-- Jeremiah 38:18 (Pym 64, 4754). -/
def v2_166 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Nun, .Tav, .Nun, .He],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Pe, .Vav, .He],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Tet],
    [.Mem, .Yod, .Dalet, .MemFinal]
  ]
theorem v2_166_pair : verseCount .Hebrew v2_166 = 64 ∧ verseTotal .Hebrew v2_166 = 4754 := ⟨rfl, rfl⟩

/-- Jeremiah 38:19 (Pym 75, 4118). -/
def v2_167 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Alef, .Gimel],
    [.Alef, .Tav],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Pe, .NunFinal],
    [.Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Yod],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Vav, .He, .Tav, .Ayin, .Lamed, .Lamed, .Vav],
    [.Bet, .Yod]
  ]
theorem v2_167_pair : verseCount .Hebrew v2_167 = 75 ∧ verseTotal .Hebrew v2_167 = 4118 := ⟨rfl, rfl⟩

/-- Jeremiah 38:20 (Pym 59, 3470). -/
def v2_168 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Vav],
    [.Shin, .Mem, .Ayin],
    [.Nun, .Alef],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .KafFinal],
    [.Vav, .Tav, .Het, .Yod],
    [.Nun, .Pe, .Shin, .KafFinal]
  ]
theorem v2_168_pair : verseCount .Hebrew v2_168 = 59 ∧ verseTotal .Hebrew v2_168 = 3470 := ⟨rfl, rfl⟩

/-- Jeremiah 38:21 (Pym 31, 2081). -/
def v2_169 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Mem, .Alef, .NunFinal],
    [.Alef, .Tav, .He],
    [.Lamed, .Tsadi, .Alef, .Tav],
    [.Zayin, .He],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Resh, .Alef, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_169_pair : verseCount .Hebrew v2_169 = 31 ∧ verseTotal .Hebrew v2_169 = 2081 := ⟨rfl, rfl⟩

/-- Jeremiah 38:22 (Pym 98, 6181). -/
def v2_170 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Shin, .Alef, .Resh, .Vav],
    [.Bet, .Bet, .Yod, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Vav, .Tsadi, .Alef, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .He, .Nun, .He],
    [.Alef, .Mem, .Resh, .Vav, .Tav],
    [.He, .Samekh, .Yod, .Tav, .Vav, .KafFinal],
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Lamed, .KafFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.Shin, .Lamed, .Mem, .KafFinal],
    [.He, .Tet, .Bet, .Ayin, .Vav],
    [.Bet, .Bet, .TsadiFinal],
    [.Resh, .Gimel, .Lamed, .KafFinal],
    [.Nun, .Samekh, .Gimel, .Vav],
    [.Alef, .Het, .Vav, .Resh]
  ]
theorem v2_170_pair : verseCount .Hebrew v2_170 = 98 ∧ verseTotal .Hebrew v2_170 = 6181 := ⟨rfl, rfl⟩

/-- Jeremiah 38:23 (Pym 77, 6677). -/
def v2_171 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Nun, .Shin, .Yod, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Mem, .Vav, .Tsadi, .Alef, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav, .He],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Tet],
    [.Mem, .Yod, .Dalet, .MemFinal],
    [.Kaf, .Yod],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Tav, .Tav, .Pe, .Shin],
    [.Vav, .Alef, .Tav],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Tav, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_171_pair : verseCount .Hebrew v2_171 = 77 ∧ verseTotal .Hebrew v2_171 = 6677 := ⟨rfl, rfl⟩

/-- Jeremiah 38:24 (Pym 44, 2382). -/
def v2_172 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Mem, .Vav, .Tav]
  ]
theorem v2_172_pair : verseCount .Hebrew v2_172 = 44 ∧ verseTotal .Hebrew v2_172 = 2382 := ⟨rfl, rfl⟩

/-- Jeremiah 38:25 (Pym 94, 4984). -/
def v2_173 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Yod, .Shin, .Mem, .Ayin, .Vav],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Dalet, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Vav, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Gimel, .Yod, .Dalet, .He],
    [.Nun, .Alef],
    [.Lamed, .Nun, .Vav],
    [.Mem, .He],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Het, .Dalet],
    [.Mem, .Mem, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Mem, .Yod, .Tav, .KafFinal],
    [.Vav, .Mem, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.He, .Mem, .Lamed, .KafFinal]
  ]
theorem v2_173_pair : verseCount .Hebrew v2_173 = 94 ∧ verseTotal .Hebrew v2_173 = 4984 := ⟨rfl, rfl⟩

/-- Jeremiah 38:26 (Pym 56, 4685). -/
def v2_174 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Mem, .Pe, .Yod, .Lamed],
    [.Alef, .Nun, .Yod],
    [.Tav, .Het, .Nun, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Shin, .Yod, .Bet, .Nun, .Yod],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .Nun, .Tav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Shin, .MemFinal]
  ]
theorem v2_174_pair : verseCount .Hebrew v2_174 = 56 ∧ verseTotal .Hebrew v2_174 = 4685 := ⟨rfl, rfl⟩

/-- Jeremiah 38:27 (Pym 81, 4257). -/
def v2_175 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.He, .Shin, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Lamed, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Yod, .Het, .Resh, .Shin, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Mem, .Ayin],
    [.He, .Dalet, .Bet, .Resh]
  ]
theorem v2_175_pair : verseCount .Hebrew v2_175 = 81 ∧ verseTotal .Hebrew v2_175 = 4257 := ⟨rfl, rfl⟩

/-- Jeremiah 38:28 (Pym 57, 3716). -/
def v2_176 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_176_pair : verseCount .Hebrew v2_176 = 57 ∧ verseTotal .Hebrew v2_176 = 3716 := ⟨rfl, rfl⟩

/-- Jeremiah 39:1 (Pym 75, 4660). -/
def v2_177 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Nun, .He],
    [.He, .Tav, .Shin, .Ayin, .Yod, .Tav],
    [.Lamed, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Ayin, .Shin, .Resh, .Yod],
    [.Bet, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.Het, .Yod, .Lamed, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .He]
  ]
theorem v2_177_pair : verseCount .Hebrew v2_177 = 75 ∧ verseTotal .Hebrew v2_177 = 4660 := ⟨rfl, rfl⟩

/-- Jeremiah 39:2 (Pym 47, 4154). -/
def v2_178 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Shin, .Tav, .Yod],
    [.Ayin, .Shin, .Resh, .He],
    [.Shin, .Nun, .He],
    [.Lamed, .Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Tav, .Shin, .Ayin, .He],
    [.Lamed, .Het, .Dalet, .Shin],
    [.He, .Bet, .Qof, .Ayin, .He],
    [.He, .Ayin, .Yod, .Resh]
  ]
theorem v2_178_pair : verseCount .Hebrew v2_178 = 47 ∧ verseTotal .Hebrew v2_178 = 4154 := ⟨rfl, rfl⟩

/-- Jeremiah 39:3 (Pym 87, 7553). -/
def v2_179 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.He, .Tav, .Vav, .KafFinal],
    [.Nun, .Resh, .Gimel, .Lamed],
    [.Shin, .Resh],
    [.Alef, .Tsadi, .Resh],
    [.Samekh, .Mem, .Gimel, .Resh],
    [.Nun, .Bet, .Vav],
    [.Shin, .Resh],
    [.Samekh, .Kaf, .Yod, .MemFinal],
    [.Resh, .Bet],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Nun, .Resh, .Gimel, .Lamed],
    [.Shin, .Resh],
    [.Alef, .Tsadi, .Resh],
    [.Resh, .Bet],
    [.Mem, .Gimel],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Shin, .Resh, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_179_pair : verseCount .Hebrew v2_179 = 87 ∧ verseTotal .Hebrew v2_179 = 7553 := ⟨rfl, rfl⟩

/-- Jeremiah 39:4 (Pym 93, 4590). -/
def v2_180 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Yod, .Bet, .Resh, .Het, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Dalet, .Resh, .KafFinal],
    [.Gimel, .NunFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.He, .Het, .Mem, .Tav, .Yod, .MemFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Dalet, .Resh, .KafFinal],
    [.He, .Ayin, .Resh, .Bet, .He]
  ]
theorem v2_180_pair : verseCount .Hebrew v2_180 = 93 ∧ verseTotal .Hebrew v2_180 = 4590 := ⟨rfl, rfl⟩

/-- Jeremiah 39:5 (Pym 100, 6715). -/
def v2_181 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Resh, .Dalet, .Pe, .Vav],
    [.Het, .Yod, .Lamed],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .He, .MemFinal],
    [.Vav, .Yod, .Shin, .Gimel, .Vav],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Ayin, .Resh, .Bet, .Vav, .Tav],
    [.Yod, .Resh, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Ayin, .Lamed, .He, .Vav],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Resh, .Bet, .Lamed, .Tav, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Het, .Mem, .Tav],
    [.Vav, .Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Tav, .Vav],
    [.Mem, .Shin, .Pe, .Tet, .Yod, .MemFinal]
  ]
theorem v2_181_pair : verseCount .Hebrew v2_181 = 100 ∧ verseTotal .Hebrew v2_181 = 6715 := ⟨rfl, rfl⟩

/-- Jeremiah 39:6 (Pym 55, 2696). -/
def v2_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Het, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Bet, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Bet, .Resh, .Bet, .Lamed, .He],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Het, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Shin, .Het, .Tet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_182_pair : verseCount .Hebrew v2_182 = 55 ∧ verseTotal .Hebrew v2_182 = 2696 := ⟨rfl, rfl⟩

/-- Jeremiah 39:7 (Pym 41, 2625). -/
def v2_183 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Yod, .Alef, .Samekh, .Resh, .He, .Vav],
    [.Bet, .Nun, .Het, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Alef, .Tav, .Vav],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v2_183_pair : verseCount .Hebrew v2_183 = 41 ∧ verseTotal .Hebrew v2_183 = 2625 := ⟨rfl, rfl⟩

/-- Jeremiah 39:8 (Pym 49, 5109). -/
def v2_184 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Shin, .Resh, .Pe, .Vav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Shin],
    [.Vav, .Alef, .Tav],
    [.Het, .Mem, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Tav, .Tsadi, .Vav]
  ]
theorem v2_184_pair : verseCount .Hebrew v2_184 = 49 ∧ verseTotal .Hebrew v2_184 = 5109 := ⟨rfl, rfl⟩

/-- Jeremiah 39:9 (Pym 78, 5831). -/
def v2_185 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Ayin, .Yod, .Resh],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Pe, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Yod, .Tav, .Resh],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.He, .Gimel, .Lamed, .He],
    [.Nun, .Bet, .Vav, .Zayin, .Resh],
    [.Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_185_pair : verseCount .Hebrew v2_185 = 78 ∧ verseTotal .Hebrew v2_185 = 5831 := ⟨rfl, rfl⟩

/-- Jeremiah 39:10 (Pym 80, 3456). -/
def v2_186 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Dalet, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.He, .Shin, .Alef, .Yod, .Resh],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Kaf, .Resh, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Bet, .Yod, .MemFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v2_186_pair : verseCount .Hebrew v2_186 = 80 ∧ verseTotal .Hebrew v2_186 = 3456 := ⟨rfl, rfl⟩

/-- Jeremiah 39:11 (Pym 49, 2058). -/
def v2_187 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Vav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_187_pair : verseCount .Hebrew v2_187 = 49 ∧ verseTotal .Hebrew v2_187 = 2058 := ⟨rfl, rfl⟩

/-- Jeremiah 39:12 (Pym 56, 3431). -/
def v2_188 : VerseOf .Hebrew := [
    [.Qof, .Het, .Nun, .Vav],
    [.Vav, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Ayin, .Shin],
    [.Lamed, .Vav],
    [.Mem, .Alef, .Vav, .Mem, .He],
    [.Resh, .Ayin],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .He],
    [.Ayin, .Mem, .Vav]
  ]
theorem v2_188_pair : verseCount .Hebrew v2_188 = 56 ∧ verseTotal .Hebrew v2_188 = 3431 := ⟨rfl, rfl⟩

/-- Jeremiah 39:13 (Pym 60, 3617). -/
def v2_189 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Vav, .Nun, .Bet, .Vav, .Shin, .Zayin, .Bet, .NunFinal],
    [.Resh, .Bet],
    [.Samekh, .Resh, .Yod, .Samekh],
    [.Vav, .Nun, .Resh, .Gimel, .Lamed],
    [.Shin, .Resh],
    [.Alef, .Tsadi, .Resh],
    [.Resh, .Bet],
    [.Mem, .Gimel],
    [.Vav, .Kaf, .Lamed],
    [.Resh, .Bet, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_189_pair : verseCount .Hebrew v2_189 = 60 ∧ verseTotal .Hebrew v2_189 = 3617 := ⟨rfl, rfl⟩

/-- Jeremiah 39:14 (Pym 80, 4872). -/
def v2_190 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Vav, .Yod, .Tav, .Nun, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Lamed, .He, .Vav, .Tsadi, .Alef, .He, .Vav],
    [.Alef, .Lamed],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal]
  ]
theorem v2_190_pair : verseCount .Hebrew v2_190 = 80 ∧ verseTotal .Hebrew v2_190 = 4872 := ⟨rfl, rfl⟩

/-- Jeremiah 39:15 (Pym 41, 2179). -/
def v2_191 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Bet, .He, .Yod, .Tav, .Vav],
    [.Ayin, .Tsadi, .Vav, .Resh],
    [.Bet, .Het, .Tsadi, .Resh],
    [.He, .Mem, .Tet, .Resh, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_191_pair : verseCount .Hebrew v2_191 = 41 ∧ verseTotal .Hebrew v2_191 = 2179 := ⟨rfl, rfl⟩

/-- Jeremiah 39:16 (Pym 100, 5093). -/
def v2_192 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .KafFinal],
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.He, .Kaf, .Vav, .Shin, .Yod],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Alef, .Lamed],
    [.He, .Ayin, .Yod, .Resh],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef]
  ]
theorem v2_192_pair : verseCount .Hebrew v2_192 = 100 ∧ verseTotal .Hebrew v2_192 = 5093 := ⟨rfl, rfl⟩

/-- Jeremiah 39:17 (Pym 54, 3463). -/
def v2_193 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Lamed, .Tav, .Yod, .KafFinal],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Nun, .Tav, .NunFinal],
    [.Bet, .Yod, .Dalet],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_193_pair : verseCount .Hebrew v2_193 = 54 ∧ verseTotal .Hebrew v2_193 = 3463 := ⟨rfl, rfl⟩

/-- Jeremiah 39:18 (Pym 50, 2862). -/
def v2_194 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Tet],
    [.Alef, .Mem, .Lamed, .Tet, .KafFinal],
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.Lamed, .Alef],
    [.Tav, .Pe, .Lamed],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .KafFinal],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het, .Tav],
    [.Bet, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_194_pair : verseCount .Hebrew v2_194 = 50 ∧ verseTotal .Hebrew v2_194 = 2862 := ⟨rfl, rfl⟩

/-- Jeremiah 40:1 (Pym 109, 6460). -/
def v2_195 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Het, .Resh],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav, .Vav],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Resh, .Mem, .He],
    [.Bet, .Qof, .Het, .Tav, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Alef, .Samekh, .Vav, .Resh],
    [.Bet, .Alef, .Zayin, .Qof, .Yod, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Kaf, .Lamed],
    [.Gimel, .Lamed, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Yod, .He, .Vav, .Dalet, .He],
    [.He, .Mem, .Gimel, .Lamed, .Yod, .MemFinal],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v2_195_pair : verseCount .Hebrew v2_195 = 109 ∧ verseTotal .Hebrew v2_195 = 6460 := ⟨rfl, rfl⟩

/-- Jeremiah 40:2 (Pym 59, 2631). -/
def v2_196 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Lamed, .Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Tav],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Lamed],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_196_pair : verseCount .Hebrew v2_196 = 59 ∧ verseTotal .Hebrew v2_196 = 2631 := ⟨rfl, rfl⟩

/-- Jeremiah 40:3 (Pym 57, 3072). -/
def v2_197 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.He, .Zayin, .He]
  ]
theorem v2_197_pair : verseCount .Hebrew v2_197 = 57 ∧ verseTotal .Hebrew v2_197 = 3072 := ⟨rfl, rfl⟩

/-- Jeremiah 40:4 (Pym 136, 7527). -/
def v2_198 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Pe, .Tav, .Het, .Tav, .Yod, .KafFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Alef, .Zayin, .Qof, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .KafFinal],
    [.Alef, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Tav, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef],
    [.Vav, .Alef, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Tav, .Yod],
    [.Bet, .Bet, .Lamed],
    [.Het, .Dalet, .Lamed],
    [.Resh, .Alef, .He],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Alef, .Lamed],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .Lamed],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Shin, .Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v2_198_pair : verseCount .Hebrew v2_198 = 136 ∧ verseTotal .Hebrew v2_198 = 7527 := ⟨rfl, rfl⟩

/-- Jeremiah 40:5 (Pym 122, 7368). -/
def v2_199 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Vav, .Dalet, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Vav, .Shin, .Bet, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .Shin, .Resh],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .KafFinal],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Lamed, .Vav],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Resh, .Het, .He],
    [.Vav, .Mem, .Shin, .Alef, .Tav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .He, .Vav]
  ]
theorem v2_199_pair : verseCount .Hebrew v2_199 = 122 ∧ verseTotal .Hebrew v2_199 = 7368 := ⟨rfl, rfl⟩

/-- Jeremiah 40:6 (Pym 55, 3371). -/
def v2_200 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Shin, .Bet],
    [.Alef, .Tav, .Vav],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_200_pair : verseCount .Hebrew v2_200 = 55 ∧ verseTotal .Hebrew v2_200 = 3371 := ⟨rfl, rfl⟩

/-- Jeremiah 40:7 (Pym 113, 6660). -/
def v2_201 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Yod],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Alef, .Tav, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tet, .PeFinal],
    [.Vav, .Mem, .Dalet, .Lamed, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Gimel, .Lamed, .Vav],
    [.Bet, .Bet, .Lamed, .He]
  ]
theorem v2_201_pair : verseCount .Hebrew v2_201 = 113 ∧ verseTotal .Hebrew v2_201 = 6660 := ⟨rfl, rfl⟩

/-- Jeremiah 40:8 (Pym 102, 6192). -/
def v2_202 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He, .Vav],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Yod, .Vav, .Nun, .Tav, .NunFinal],
    [.Bet, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Vav, .Shin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.Tav, .Nun, .Het, .Mem, .Tav],
    [.Vav, .Bet, .Nun, .Yod],
    [.Ayin, .Vav, .Pe, .Yod],
    [.He, .Nun, .Tet, .Pe, .Tav, .Yod],
    [.Vav, .Yod, .Zayin, .Nun, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.He, .Mem, .Ayin, .Kaf, .Tav, .Yod],
    [.He, .Mem, .He],
    [.Vav, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal]
  ]
theorem v2_202_pair : verseCount .Hebrew v2_202 = 102 ∧ verseTotal .Hebrew v2_202 = 6192 := ⟨rfl, rfl⟩

/-- Jeremiah 40:9 (Pym 84, 4417). -/
def v2_203 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Ayin],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Lamed, .Alef, .Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Ayin, .Bet, .Vav, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Ayin, .Bet, .Dalet, .Vav],
    [.Alef, .Tav],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_203_pair : verseCount .Hebrew v2_203 = 84 ∧ verseTotal .Hebrew v2_203 = 4417 := ⟨rfl, rfl⟩

/-- Jeremiah 40:10 (Pym 89, 6138). -/
def v2_204 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Nun, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Yod, .Shin, .Bet],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Bet, .Alef, .Vav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Vav, .Alef, .Tav, .MemFinal],
    [.Alef, .Samekh, .Pe, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Qof, .Yod, .TsadiFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Shin, .Mem, .Vav],
    [.Bet, .Kaf, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Bet, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Tav, .Pe, .Shin, .Tav, .MemFinal]
  ]
theorem v2_204_pair : verseCount .Hebrew v2_204 = 89 ∧ verseTotal .Hebrew v2_204 = 6138 := ⟨rfl, rfl⟩

/-- Jeremiah 40:11 (Pym 107, 5870). -/
def v2_205 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .MemFinal],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Vav, .Bet, .Alef, .Dalet, .Vav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Bet, .Kaf, .Lamed],
    [.He, .Alef, .Resh, .Tsadi, .Vav, .Tav],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Kaf, .Yod],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal]
  ]
theorem v2_205_pair : verseCount .Hebrew v2_205 = 107 ∧ verseTotal .Hebrew v2_205 = 5870 := ⟨rfl, rfl⟩

/-- Jeremiah 40:12 (Pym 79, 3795). -/
def v2_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Mem, .Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Alef, .Samekh, .Pe, .Vav],
    [.Yod, .Yod, .NunFinal],
    [.Vav, .Qof, .Yod, .TsadiFinal],
    [.He, .Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_206_pair : verseCount .Hebrew v2_206 = 79 ∧ verseTotal .Hebrew v2_206 = 3795 := ⟨rfl, rfl⟩

/-- Jeremiah 40:13 (Pym 47, 2689). -/
def v2_207 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Dalet, .He],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He]
  ]
theorem v2_207_pair : verseCount .Hebrew v2_207 = 47 ∧ verseTotal .Hebrew v2_207 = 2689 := ⟨rfl, rfl⟩

/-- Jeremiah 40:14 (Pym 84, 4542). -/
def v2_208 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.He, .Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Bet, .Ayin, .Lamed, .Yod, .Samekh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Shin, .Lamed, .Het],
    [.Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Lamed, .He, .Kaf, .Tav, .KafFinal],
    [.Nun, .Pe, .Shin],
    [.Vav, .Lamed, .Alef],
    [.He, .Alef, .Mem, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal]
  ]
theorem v2_208_pair : verseCount .Hebrew v2_208 = 84 ∧ verseTotal .Hebrew v2_208 = 4542 := ⟨rfl, rfl⟩

/-- Jeremiah 40:15 (Pym 117, 6149). -/
def v2_209 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Kaf, .He],
    [.Nun, .Alef],
    [.Vav, .Alef, .Kaf, .He],
    [.Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Lamed, .Mem, .He],
    [.Yod, .Kaf, .Kaf, .He],
    [.Nun, .Pe, .Shin],
    [.Vav, .Nun, .Pe, .Tsadi, .Vav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Nun, .Qof, .Bet, .Tsadi, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Alef, .Bet, .Dalet, .He],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_209_pair : verseCount .Hebrew v2_209 = 117 ∧ verseTotal .Hebrew v2_209 = 6149 := ⟨rfl, rfl⟩

/-- Jeremiah 40:16 (Pym 63, 4195). -/
def v2_210 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.He, .Zayin, .He],
    [.Kaf, .Yod],
    [.Shin, .Qof, .Resh],
    [.Alef, .Tav, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed]
  ]
theorem v2_210_pair : verseCount .Hebrew v2_210 = 63 ∧ verseTotal .Hebrew v2_210 = 4195 := ⟨rfl, rfl⟩

/-- Jeremiah 41:1 (Pym 109, 6047). -/
def v2_211 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Het, .Dalet, .Shin],
    [.He, .Shin, .Bet, .Yod, .Ayin, .Yod],
    [.Bet, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Lamed, .Yod, .Shin, .Mem, .Ayin],
    [.Mem, .Zayin, .Resh, .Ayin],
    [.He, .Mem, .Lamed, .Vav, .Kaf, .He],
    [.Vav, .Resh, .Bet, .Yod],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.He, .Mem, .Tsadi, .Pe, .Tav, .He],
    [.Vav, .Yod, .Alef, .Kaf, .Lamed, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Het, .MemFinal],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .Mem, .Tsadi, .Pe, .He]
  ]
theorem v2_211_pair : verseCount .Hebrew v2_211 = 109 ∧ verseTotal .Hebrew v2_211 = 6047 := ⟨rfl, rfl⟩

/-- Jeremiah 41:2 (Pym 90, 6871). -/
def v2_212 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Ayin, .Shin, .Resh, .Tav],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Kaf, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Mem, .Tav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_212_pair : verseCount .Hebrew v2_212 = 90 ∧ verseTotal .Hebrew v2_212 = 6871 := ⟨rfl, rfl⟩

/-- Jeremiah 41:3 (Pym 74, 5327). -/
def v2_213 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Alef, .Tav],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.He, .Kaf, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed]
  ]
theorem v2_213_pair : verseCount .Hebrew v2_213 = 74 ∧ verseTotal .Hebrew v2_213 = 5327 := ⟨rfl, rfl⟩

/-- Jeremiah 41:4 (Pym 34, 1830). -/
def v2_214 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .Shin, .Nun, .Yod],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Vav, .Alef, .Yod, .Shin],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin]
  ]
theorem v2_214_pair : verseCount .Hebrew v2_214 = 34 ∧ verseTotal .Hebrew v2_214 = 1830 := ⟨rfl, rfl⟩

/-- Jeremiah 41:5 (Pym 86, 4545). -/
def v2_215 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Shin, .Kaf, .MemFinal],
    [.Mem, .Shin, .Lamed, .Vav],
    [.Vav, .Mem, .Shin, .Mem, .Resh, .Vav, .NunFinal],
    [.Shin, .Mem, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Mem, .Gimel, .Lamed, .Het, .Yod],
    [.Zayin, .Qof, .NunFinal],
    [.Vav, .Qof, .Resh, .Ayin, .Yod],
    [.Bet, .Gimel, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav, .Gimel, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Mem, .Nun, .Het, .He],
    [.Vav, .Lamed, .Bet, .Vav, .Nun, .He],
    [.Bet, .Yod, .Dalet, .MemFinal],
    [.Lamed, .He, .Bet, .Yod, .Alef],
    [.Bet, .Yod, .Tav],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_215_pair : verseCount .Hebrew v2_215 = 86 ∧ verseTotal .Hebrew v2_215 = 4545 := ⟨rfl, rfl⟩

/-- Jeremiah 41:6 (Pym 79, 3876). -/
def v2_216 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Lamed, .Qof, .Resh, .Alef, .Tav, .MemFinal],
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.He, .Lamed, .KafFinal],
    [.He, .Lamed, .KafFinal],
    [.Vav, .Bet, .Kaf, .He],
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Pe, .Gimel, .Shin],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Alef, .Lamed],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal]
  ]
theorem v2_216_pair : verseCount .Hebrew v2_216 = 79 ∧ verseTotal .Hebrew v2_216 = 3876 := ⟨rfl, rfl⟩

/-- Jeremiah 41:7 (Pym 62, 4235). -/
def v2_217 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Bet, .Vav, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Het, .Tet, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Alef, .Lamed],
    [.Tav, .Vav, .KafFinal],
    [.He, .Bet, .Vav, .Resh],
    [.He, .Vav, .Alef],
    [.Vav, .He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav]
  ]
theorem v2_217_pair : verseCount .Hebrew v2_217 = 62 ∧ verseTotal .Hebrew v2_217 = 4235 := ⟨rfl, rfl⟩

/-- Jeremiah 41:8 (Pym 95, 6292). -/
def v2_218 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Shin, .Resh, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .Vav],
    [.Bet, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Tav, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Nun, .Vav],
    [.Mem, .Tet, .Mem, .Nun, .Yod, .MemFinal],
    [.Bet, .Shin, .Dalet, .He],
    [.Het, .Tet, .Yod, .MemFinal],
    [.Vav, .Shin, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Mem, .NunFinal],
    [.Vav, .Dalet, .Bet, .Shin],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.He, .Mem, .Yod, .Tav, .MemFinal],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.Alef, .Het, .Yod, .He, .MemFinal]
  ]
theorem v2_218_pair : verseCount .Hebrew v2_218 = 95 ∧ verseTotal .Hebrew v2_218 = 6292 := ⟨rfl, rfl⟩

/-- Jeremiah 41:9 (Pym 107, 7480). -/
def v2_219 : VerseOf .Hebrew := [
    [.Vav, .He, .Bet, .Vav, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Lamed, .Yod, .KafFinal],
    [.Shin, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Gimel, .Resh, .Yod],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Bet, .Yod, .Dalet],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.He, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Alef, .Samekh, .Alef],
    [.Mem, .Pe, .Nun, .Yod],
    [.Bet, .Ayin, .Shin, .Alef],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .Vav],
    [.Mem, .Lamed, .Alef],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He, .Vav],
    [.Het, .Lamed, .Lamed, .Yod, .MemFinal]
  ]
theorem v2_219_pair : verseCount .Hebrew v2_219 = 107 ∧ verseTotal .Hebrew v2_219 = 7480 := ⟨rfl, rfl⟩

/-- Jeremiah 41:10 (Pym 133, 9277). -/
def v2_220 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Nun, .Shin, .Alef, .Resh, .Yod, .MemFinal],
    [.Bet, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Vav, .Yod, .Shin, .Bet, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Lamed, .Ayin, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v2_220_pair : verseCount .Hebrew v2_220 = 133 ∧ verseTotal .Hebrew v2_220 = 9277 := ⟨rfl, rfl⟩

/-- Jeremiah 41:11 (Pym 60, 5112). -/
def v2_221 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He]
  ]
theorem v2_221_pair : verseCount .Hebrew v2_221 = 60 ∧ verseTotal .Hebrew v2_221 = 5112 := ⟨rfl, rfl⟩

/-- Jeremiah 41:12 (Pym 67, 3867). -/
def v2_222 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Lamed, .He, .Lamed, .Het, .MemFinal],
    [.Ayin, .MemFinal],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Vav, .Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Alef, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Yod, .MemFinal],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v2_222_pair : verseCount .Hebrew v2_222 = 67 ∧ verseTotal .Hebrew v2_222 = 3867 := ⟨rfl, rfl⟩

/-- Jeremiah 41:13 (Pym 63, 5409). -/
def v2_223 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Yod, .Shin, .Mem, .Het, .Vav]
  ]
theorem v2_223_pair : verseCount .Hebrew v2_223 = 63 ∧ verseTotal .Hebrew v2_223 = 5409 := ⟨rfl, rfl⟩

/-- Jeremiah 41:14 (Pym 51, 2729). -/
def v2_224 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Samekh, .Bet, .Vav],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het]
  ]
theorem v2_224_pair : verseCount .Hebrew v2_224 = 51 ∧ verseTotal .Hebrew v2_224 = 2729 := ⟨rfl, rfl⟩

/-- Jeremiah 41:15 (Pym 50, 2580). -/
def v2_225 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Nun, .Mem, .Lamed, .Tet],
    [.Bet, .Shin, .Mem, .Nun, .He],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal]
  ]
theorem v2_225_pair : verseCount .Hebrew v2_225 = 50 ∧ verseTotal .Hebrew v2_225 = 2580 := ⟨rfl, rfl⟩

/-- Jeremiah 41:16 (Pym 136, 9762). -/
def v2_226 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet],
    [.Mem, .Alef, .Tav],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Mem, .NunFinal],
    [.He, .Mem, .Tsadi, .Pe, .He],
    [.Alef, .Het, .Resh],
    [.He, .Kaf, .He],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Shin, .Yod],
    [.He, .Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Tet, .PeFinal],
    [.Vav, .Samekh, .Resh, .Samekh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Shin, .Yod, .Bet],
    [.Mem, .Gimel, .Bet, .Ayin, .Vav, .NunFinal]
  ]
theorem v2_226_pair : verseCount .Hebrew v2_226 = 136 ∧ verseTotal .Hebrew v2_226 = 9762 := ⟨rfl, rfl⟩

/-- Jeremiah 41:17 (Pym 45, 3129). -/
def v2_227 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Bet, .Gimel, .Resh, .Vav, .Tav],
    [.Kaf, .Mem, .Vav, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tsadi, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Lamed, .Het, .MemFinal],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_227_pair : verseCount .Hebrew v2_227 = 45 ∧ verseTotal .Hebrew v2_227 = 3129 := ⟨rfl, rfl⟩

/-- Jeremiah 41:18 (Pym 73, 3896). -/
def v2_228 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod, .He, .MemFinal],
    [.Kaf, .Yod],
    [.He, .Kaf, .He],
    [.Yod, .Shin, .Mem, .Ayin, .Alef, .Lamed],
    [.Bet, .NunFinal],
    [.Nun, .Tav, .Nun, .Yod, .He],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Qof, .Yod, .Dalet],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_228_pair : verseCount .Hebrew v2_228 = 73 ∧ verseTotal .Hebrew v2_228 = 3896 := ⟨rfl, rfl⟩

/-- Jeremiah 42:1 (Pym 58, 2507). -/
def v2_229 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Shin, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Yod, .Zayin, .Nun, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Vav, .Shin, .Ayin, .Yod, .He],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_229_pair : verseCount .Hebrew v2_229 = 58 ∧ verseTotal .Hebrew v2_229 = 2507 := ⟨rfl, rfl⟩

/-- Jeremiah 42:2 (Pym 105, 7312). -/
def v2_230 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Tav, .Pe, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Het, .Nun, .Tav, .Nun, .Vav],
    [.Lamed, .Pe, .Nun, .Yod, .KafFinal],
    [.Vav, .He, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.He, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Alef, .Resh, .Nun, .Vav],
    [.Mem, .Ayin, .Tet],
    [.Mem, .He, .Resh, .Bet, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Resh, .Alef, .Vav, .Tav],
    [.Alef, .Tav, .Nun, .Vav]
  ]
theorem v2_230_pair : verseCount .Hebrew v2_230 = 105 ∧ verseTotal .Hebrew v2_230 = 7312 := ⟨rfl, rfl⟩

/-- Jeremiah 42:3 (Pym 44, 2983). -/
def v2_231 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.He, .Dalet, .Resh, .KafFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Lamed, .KafFinal],
    [.Bet, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v2_231_pair : verseCount .Hebrew v2_231 = 44 ∧ verseTotal .Hebrew v2_231 = 2983 := ⟨rfl, rfl⟩

/-- Jeremiah 42:4 (Pym 98, 4672). -/
def v2_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Tav, .Pe, .Lamed, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Dalet, .Bet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .He, .Yod, .He],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Nun, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Gimel, .Yod, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Mem, .Nun, .Ayin],
    [.Mem, .Kaf, .MemFinal],
    [.Dalet, .Bet, .Resh]
  ]
theorem v2_232_pair : verseCount .Hebrew v2_232 = 98 ∧ verseTotal .Hebrew v2_232 = 4672 := ⟨rfl, rfl⟩

/-- Jeremiah 42:5 (Pym 76, 3312). -/
def v2_233 : VerseOf .Hebrew := [
    [.Vav, .He, .Mem, .He],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Yod, .He, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Ayin, .Dalet],
    [.Alef, .Mem, .Tav],
    [.Vav, .Nun, .Alef, .Mem, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Kaf, .Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Shin, .Lamed, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .KafFinal],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.Nun, .Ayin, .Shin, .He]
  ]
theorem v2_233_pair : verseCount .Hebrew v2_233 = 76 ∧ verseTotal .Hebrew v2_233 = 3312 := ⟨rfl, rfl⟩

/-- Jeremiah 42:6 (Pym 80, 4079). -/
def v2_234 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Tet, .Vav, .Bet],
    [.Vav, .Alef, .MemFinal],
    [.Resh, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Vav],
    [.Shin, .Lamed, .Het, .Yod, .MemFinal],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Yod, .Yod, .Tet, .Bet],
    [.Lamed, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav]
  ]
theorem v2_234_pair : verseCount .Hebrew v2_234 = 80 ∧ verseTotal .Hebrew v2_234 = 4079 := ⟨rfl, rfl⟩

/-- Jeremiah 42:7 (Pym 34, 1896). -/
def v2_235 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .TsadiFinal],
    [.Ayin, .Shin, .Resh, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav]
  ]
theorem v2_235_pair : verseCount .Hebrew v2_235 = 34 ∧ verseTotal .Hebrew v2_235 = 1896 := ⟨rfl, rfl⟩

/-- Jeremiah 42:8 (Pym 56, 2993). -/
def v2_236 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Resh, .Alef],
    [.Alef, .Lamed],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .Vav],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Lamed, .Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_236_pair : verseCount .Hebrew v2_236 = 56 ∧ verseTotal .Hebrew v2_236 = 2993 := ⟨rfl, rfl⟩

/-- Jeremiah 42:9 (Pym 59, 4208). -/
def v2_237 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .He, .Pe, .Yod, .Lamed],
    [.Tav, .Het, .Nun, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod, .Vav]
  ]
theorem v2_237_pair : verseCount .Hebrew v2_237 = 59 ∧ verseTotal .Hebrew v2_237 = 4208 := ⟨rfl, rfl⟩

/-- Jeremiah 42:10 (Pym 75, 6985). -/
def v2_238 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Bet],
    [.Tav, .Shin, .Bet, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Vav, .Bet, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .He, .Resh, .Samekh],
    [.Vav, .Nun, .Tet, .Ayin, .Tav, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Tav, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Alef, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Yod],
    [.Lamed, .Kaf, .MemFinal]
  ]
theorem v2_238_pair : verseCount .Hebrew v2_238 = 75 ∧ verseTotal .Hebrew v2_238 = 6985 := ⟨rfl, rfl⟩

/-- Jeremiah 42:11 (Pym 84, 5368). -/
def v2_239 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .He, .Vav, .Shin, .Yod, .Ayin],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Lamed, .He, .Tsadi, .Yod, .Lamed],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Mem, .Yod, .Dalet, .Vav]
  ]
theorem v2_239_pair : verseCount .Hebrew v2_239 = 84 ∧ verseTotal .Hebrew v2_239 = 5368 := ⟨rfl, rfl⟩

/-- Jeremiah 42:12 (Pym 37, 2880). -/
def v2_240 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .NunFinal],
    [.Lamed, .Kaf, .MemFinal],
    [.Resh, .Het, .Mem, .Yod, .MemFinal],
    [.Vav, .Resh, .Het, .MemFinal],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .He, .Shin, .Yod, .Bet],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .Dalet, .Mem, .Tav, .Kaf, .MemFinal]
  ]
theorem v2_240_pair : verseCount .Hebrew v2_240 = 37 ∧ verseTotal .Hebrew v2_240 = 2880 := ⟨rfl, rfl⟩

/-- Jeremiah 42:13 (Pym 46, 3020). -/
def v2_241 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Bet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.He, .Zayin, .Alef, .Tav],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Ayin],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_241_pair : verseCount .Hebrew v2_241 = 46 ∧ verseTotal .Hebrew v2_241 = 3020 := ⟨rfl, rfl⟩

/-- Jeremiah 42:14 (Pym 65, 4357). -/
def v2_242 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Kaf, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Bet, .Vav, .Alef],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Resh, .Alef, .He],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Vav, .Pe, .Resh],
    [.Lamed, .Alef],
    [.Nun, .Shin, .Mem, .Ayin],
    [.Vav, .Lamed, .Lamed, .Het, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Resh, .Ayin, .Bet],
    [.Vav, .Shin, .MemFinal],
    [.Nun, .Shin, .Bet]
  ]
theorem v2_242_pair : verseCount .Hebrew v2_242 = 65 ∧ verseTotal .Hebrew v2_242 = 4357 := ⟨rfl, rfl⟩

/-- Jeremiah 42:15 (Pym 88, 6813). -/
def v2_243 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Vav, .MemFinal],
    [.Tav, .Shin, .Mem, .Vav, .NunFinal],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Bet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v2_243_pair : verseCount .Hebrew v2_243 = 88 ∧ verseTotal .Hebrew v2_243 = 6813 := ⟨rfl, rfl⟩

/-- Jeremiah 42:16 (Pym 87, 7892). -/
def v2_244 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.He, .Het, .Resh, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Yod, .Resh, .Alef, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .He],
    [.Shin, .MemFinal],
    [.Tav, .Shin, .Yod, .Gimel],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Resh, .Ayin, .Bet],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Dalet, .Alef, .Gimel, .Yod, .MemFinal],
    [.Mem, .Mem, .Nun, .Vav],
    [.Shin, .MemFinal],
    [.Yod, .Dalet, .Bet, .Qof],
    [.Alef, .Het, .Resh, .Yod, .Kaf, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .MemFinal],
    [.Tav, .Mem, .Tav, .Vav]
  ]
theorem v2_244_pair : verseCount .Hebrew v2_244 = 87 ∧ verseTotal .Hebrew v2_244 = 7892 := ⟨rfl, rfl⟩

/-- Jeremiah 42:17 (Pym 101, 6107). -/
def v2_245 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Vav],
    [.Alef, .Tav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Lamed, .He, .MemFinal],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Vav, .Pe, .Lamed, .Yod, .Tet],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_245_pair : verseCount .Hebrew v2_245 = 101 ∧ verseTotal .Hebrew v2_245 = 6107 := ⟨rfl, rfl⟩

/-- Jeremiah 42:18 (Pym 123, 8706). -/
def v2_246 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .KafFinal],
    [.Alef, .Pe, .Yod],
    [.Vav, .Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Shin, .Bet, .Yod],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Kaf, .NunFinal],
    [.Tav, .Tav, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Bet, .Alef, .Kaf, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He],
    [.Vav, .Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Vav, .Lamed, .Het, .Resh, .Pe, .He],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Alef, .Tav],
    [.He, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_246_pair : verseCount .Hebrew v2_246 = 123 ∧ verseTotal .Hebrew v2_246 = 8706 := ⟨rfl, rfl⟩

/-- Jeremiah 42:19 (Pym 55, 3379). -/
def v2_247 : VerseOf .Hebrew := [
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.He, .Ayin, .Yod, .Dalet, .Tav, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal]
  ]
theorem v2_247_pair : verseCount .Hebrew v2_247 = 55 ∧ verseTotal .Hebrew v2_247 = 3379 := ⟨rfl, rfl⟩

/-- Jeremiah 42:20 (Pym 103, 6359). -/
def v2_248 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Tav, .Ayin, .Tav, .Yod, .MemFinal],
    [.Bet, .Nun, .Pe, .Shin, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Shin, .Lamed, .Het, .Tav, .MemFinal],
    [.Alef, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.He, .Tav, .Pe, .Lamed, .Lamed],
    [.Bet, .Ayin, .Dalet, .Nun, .Vav],
    [.Alef, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Vav, .Kaf, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Kaf, .NunFinal],
    [.He, .Gimel, .Dalet],
    [.Lamed, .Nun, .Vav],
    [.Vav, .Ayin, .Shin, .Yod, .Nun, .Vav]
  ]
theorem v2_248_pair : verseCount .Hebrew v2_248 = 103 ∧ verseTotal .Hebrew v2_248 = 6359 := ⟨rfl, rfl⟩

/-- Jeremiah 42:21 (Pym 50, 2408). -/
def v2_249 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Gimel, .Dalet],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Nun, .Yod],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_249_pair : verseCount .Hebrew v2_249 = 50 ∧ verseTotal .Hebrew v2_249 = 2408 := ⟨rfl, rfl⟩

/-- Jeremiah 42:22 (Pym 54, 4552). -/
def v2_250 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Yod, .Dalet, .Ayin],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh],
    [.Tav, .Mem, .Vav, .Tav, .Vav],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Het, .Pe, .Tsadi, .Tav, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v2_250_pair : verseCount .Hebrew v2_250 = 54 ∧ verseTotal .Hebrew v2_250 = 4552 := ⟨rfl, rfl⟩

/-- Jeremiah 43:1 (Pym 80, 3795). -/
def v2_251 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Kaf, .Lamed, .Vav, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Lamed, .Dalet, .Bet, .Resh],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Shin, .Lamed, .Het, .Vav],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .He, .MemFinal],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He]
  ]
theorem v2_251_pair : verseCount .Hebrew v2_251 = 80 ∧ verseTotal .Hebrew v2_251 = 3795 := ⟨rfl, rfl⟩

/-- Jeremiah 43:2 (Pym 103, 6047). -/
def v2_252 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Zayin, .Resh, .Yod, .He],
    [.Bet, .NunFinal],
    [.He, .Vav, .Shin, .Ayin, .Yod, .He],
    [.Vav, .Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Zayin, .Dalet, .Yod, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Shin, .Qof, .Resh],
    [.Alef, .Tav, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Het, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod, .Nun, .Vav],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Bet, .Alef, .Vav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal]
  ]
theorem v2_252_pair : verseCount .Hebrew v2_252 = 103 ∧ verseTotal .Hebrew v2_252 = 6047 := ⟨rfl, rfl⟩

/-- Jeremiah 43:3 (Pym 64, 5319). -/
def v2_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Mem, .Samekh, .Yod, .Tav],
    [.Alef, .Tav, .KafFinal],
    [.Bet, .Nun, .Vav],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Yod, .Dalet],
    [.He, .Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Lamed, .He, .Mem, .Yod, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Vav, .Lamed, .He, .Gimel, .Lamed, .Vav, .Tav],
    [.Alef, .Tav, .Nun, .Vav],
    [.Bet, .Bet, .Lamed]
  ]
theorem v2_253_pair : verseCount .Hebrew v2_253 = 64 ∧ verseTotal .Hebrew v2_253 = 5319 := ⟨rfl, rfl⟩

/-- Jeremiah 43:4 (Pym 55, 2990). -/
def v2_254 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_254_pair : verseCount .Hebrew v2_254 = 55 ∧ verseTotal .Hebrew v2_254 = 2990 := ⟨rfl, rfl⟩

/-- Jeremiah 43:5 (Pym 76, 5103). -/
def v2_255 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Yod, .Vav, .Het, .Nun, .NunFinal],
    [.Bet, .NunFinal],
    [.Qof, .Resh, .Het],
    [.Vav, .Kaf, .Lamed],
    [.Shin, .Resh, .Yod],
    [.He, .Het, .Yod, .Lamed, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Bet, .Vav],
    [.Mem, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Het, .Vav],
    [.Shin, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_255_pair : verseCount .Hebrew v2_255 = 76 ∧ verseTotal .Hebrew v2_255 = 5103 := ⟨rfl, rfl⟩

/-- Jeremiah 43:6 (Pym 112, 7847). -/
def v2_256 : VerseOf .Hebrew := [
    [.Alef, .Tav],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Tet, .PeFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Nun, .Vav, .Tav],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Nun, .Pe, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Nun, .Yod, .Het],
    [.Nun, .Bet, .Vav, .Zayin, .Resh, .Alef, .Dalet, .NunFinal],
    [.Resh, .Bet],
    [.Tet, .Bet, .Het, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet, .Lamed, .Yod, .He, .Vav],
    [.Bet, .NunFinal],
    [.Alef, .Het, .Yod, .Qof, .MemFinal],
    [.Bet, .NunFinal],
    [.Shin, .Pe, .NunFinal],
    [.Vav, .Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Vav, .Alef, .Tav],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He, .Vav]
  ]
theorem v2_256_pair : verseCount .Hebrew v2_256 = 112 ∧ verseTotal .Hebrew v2_256 = 7847 := ⟨rfl, rfl⟩

/-- Jeremiah 43:7 (Pym 42, 2042). -/
def v2_257 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.Tav, .Het, .Pe, .Nun, .Het, .Samekh]
  ]
theorem v2_257_pair : verseCount .Hebrew v2_257 = 42 ∧ verseTotal .Hebrew v2_257 = 2042 := ⟨rfl, rfl⟩

/-- Jeremiah 43:8 (Pym 30, 1444). -/
def v2_258 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Tav, .Het, .Pe, .Nun, .Het, .Samekh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_258_pair : verseCount .Hebrew v2_258 = 30 ∧ verseTotal .Hebrew v2_258 = 1444 := ⟨rfl, rfl⟩

/-- Jeremiah 43:9 (Pym 68, 4452). -/
def v2_259 : VerseOf .Hebrew := [
    [.Qof, .Het],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Tet, .Mem, .Nun, .Tav, .MemFinal],
    [.Bet, .Mem, .Lamed, .Tet],
    [.Bet, .Mem, .Lamed, .Bet, .NunFinal],
    [.Alef, .Shin, .Resh],
    [.Bet, .Pe, .Tav, .Het],
    [.Bet, .Yod, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Bet, .Tav, .Het, .Pe, .Nun, .Het, .Samekh],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_259_pair : verseCount .Hebrew v2_259 = 68 ∧ verseTotal .Hebrew v2_259 = 4452 := ⟨rfl, rfl⟩

/-- Jeremiah 43:10 (Pym 115, 7927). -/
def v2_260 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Mem, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .He, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Lamed, .Het],
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Vav, .Shin, .Mem, .Tav, .Yod],
    [.Kaf, .Samekh, .Alef, .Vav],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Lamed, .Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Alef, .Shin, .Resh],
    [.Tet, .Mem, .Nun, .Tav, .Yod],
    [.Vav, .Nun, .Tet, .He],
    [.Alef, .Tav],
    [.Shin, .Pe, .Resh, .Vav, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v2_260_pair : verseCount .Hebrew v2_260 = 115 ∧ verseTotal .Hebrew v2_260 = 7927 := ⟨rfl, rfl⟩

/-- Jeremiah 43:11 (Pym 53, 4753). -/
def v2_261 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Alef, .He],
    [.Vav, .He, .Kaf, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Shin, .Bet, .Yod],
    [.Lamed, .Shin, .Bet, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Lamed, .Het, .Resh, .Bet],
    [.Lamed, .Het, .Resh, .Bet]
  ]
theorem v2_261_pair : verseCount .Hebrew v2_261 = 53 ∧ verseTotal .Hebrew v2_261 = 4753 := ⟨rfl, rfl⟩

/-- Jeremiah 43:12 (Pym 73, 5964). -/
def v2_262 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Tav, .Yod],
    [.Alef, .Shin],
    [.Bet, .Bet, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Resh, .Pe, .MemFinal],
    [.Vav, .Shin, .Bet, .MemFinal],
    [.Vav, .Ayin, .Tet, .He],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Tet, .He],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Mem, .Shin, .MemFinal],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal]
  ]
theorem v2_262_pair : verseCount .Hebrew v2_262 = 73 ∧ verseTotal .Hebrew v2_262 = 5964 := ⟨rfl, rfl⟩

/-- Jeremiah 43:13 (Pym 51, 5811). -/
def v2_263 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Resh],
    [.Alef, .Tav],
    [.Mem, .Tsadi, .Bet, .Vav, .Tav],
    [.Bet, .Yod, .Tav],
    [.Shin, .Mem, .Shin],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Bet, .Tav, .Yod],
    [.Alef, .Lamed, .He, .Yod],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Shin, .Resh, .PeFinal],
    [.Bet, .Alef, .Shin]
  ]
theorem v2_263_pair : verseCount .Hebrew v2_263 = 51 ∧ verseTotal .Hebrew v2_263 = 5811 := ⟨rfl, rfl⟩

/-- Jeremiah 44:1 (Pym 81, 4749). -/
def v2_264 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Yod, .He, .Vav, .Dalet, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Mem, .Gimel, .Dalet, .Lamed],
    [.Vav, .Bet, .Tav, .Het, .Pe, .Nun, .Het, .Samekh],
    [.Vav, .Bet, .Nun, .PeFinal],
    [.Vav, .Bet, .Alef, .Resh, .TsadiFinal],
    [.Pe, .Tav, .Resh, .Vav, .Samekh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_264_pair : verseCount .Hebrew v2_264 = 81 ∧ verseTotal .Hebrew v2_264 = 4749 := ⟨rfl, rfl⟩

/-- Jeremiah 44:2 (Pym 94, 6098). -/
def v2_265 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav, .MemFinal],
    [.Resh, .Alef, .Yod, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .He, .Nun, .MemFinal],
    [.Het, .Resh, .Bet, .He],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Bet, .He, .MemFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v2_265_pair : verseCount .Hebrew v2_265 = 94 ∧ verseTotal .Hebrew v2_265 = 6098 := ⟨rfl, rfl⟩

/-- Jeremiah 44:3 (Pym 67, 4944). -/
def v2_266 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin, .Tav, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Lamed, .He, .Kaf, .Ayin, .Samekh, .Nun, .Yod],
    [.Lamed, .Lamed, .Kaf, .Tav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Ayin, .Bet, .Dalet],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav, .MemFinal],
    [.He, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_266_pair : verseCount .Hebrew v2_266 = 67 ∧ verseTotal .Hebrew v2_266 = 4944 := ⟨rfl, rfl⟩

/-- Jeremiah 44:4 (Pym 68, 5713). -/
def v2_267 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Shin, .Lamed, .Het],
    [.Alef, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.He, .Nun, .Bet, .Yod, .Alef, .Yod, .MemFinal],
    [.He, .Shin, .Kaf, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Nun, .Alef],
    [.Tav, .Ayin, .Shin, .Vav],
    [.Alef, .Tav],
    [.Dalet, .Bet, .Resh],
    [.He, .Tav, .Ayin, .Bet, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Shin, .Nun, .Alef, .Tav, .Yod]
  ]
theorem v2_267_pair : verseCount .Hebrew v2_267 = 68 ∧ verseTotal .Hebrew v2_267 = 5713 := ⟨rfl, rfl⟩

/-- Jeremiah 44:5 (Pym 47, 3253). -/
def v2_268 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Tet, .Vav],
    [.Alef, .Tav],
    [.Alef, .Zayin, .Nun, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Mem, .Resh, .Ayin, .Tav, .MemFinal],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.Qof, .Tet, .Resh],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal]
  ]
theorem v2_268_pair : verseCount .Hebrew v2_268 = 47 ∧ verseTotal .Hebrew v2_268 = 3253 := ⟨rfl, rfl⟩

/-- Jeremiah 44:6 (Pym 62, 4708). -/
def v2_269 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Tav, .KafFinal],
    [.Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Pe, .Yod],
    [.Vav, .Tav, .Bet, .Ayin, .Resh],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Lamed, .Shin, .Mem, .Mem, .He],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_269_pair : verseCount .Hebrew v2_269 = 62 ∧ verseTotal .Hebrew v2_269 = 4708 := ⟨rfl, rfl⟩

/-- Jeremiah 44:7 (Pym 109, 8361). -/
def v2_270 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Mem, .He],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .Shin, .Yod, .MemFinal],
    [.Resh, .Ayin, .He],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Alef, .Lamed],
    [.Nun, .Pe, .Shin, .Tav, .Kaf, .MemFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Alef, .Shin, .He],
    [.Ayin, .Vav, .Lamed, .Lamed],
    [.Vav, .Yod, .Vav, .Nun, .Qof],
    [.Mem, .Tav, .Vav, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Bet, .Lamed, .Tav, .Yod],
    [.He, .Vav, .Tav, .Yod, .Resh],
    [.Lamed, .Kaf, .MemFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav]
  ]
theorem v2_270_pair : verseCount .Hebrew v2_270 = 109 ∧ verseTotal .Hebrew v2_270 = 8361 := ⟨rfl, rfl⟩

/-- Jeremiah 44:8 (Pym 102, 6205). -/
def v2_271 : VerseOf .Hebrew := [
    [.Lamed, .He, .Kaf, .Ayin, .Samekh, .Nun, .Yod],
    [.Bet, .Mem, .Ayin, .Shin, .Yod],
    [.Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Kaf, .Resh, .Yod, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Mem, .Ayin, .NunFinal],
    [.He, .Yod, .Vav, .Tav, .Kaf, .MemFinal],
    [.Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Vav, .Lamed, .Het, .Resh, .Pe, .He],
    [.Bet, .Kaf, .Lamed],
    [.Gimel, .Vav, .Yod, .Yod],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_271_pair : verseCount .Hebrew v2_271 = 102 ∧ verseTotal .Hebrew v2_271 = 6205 := ⟨rfl, rfl⟩

/-- Jeremiah 44:9 (Pym 92, 9923). -/
def v2_272 : VerseOf .Hebrew := [
    [.He, .Shin, .Kaf, .Het, .Tav, .MemFinal],
    [.Alef, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Mem, .Lamed, .Kaf, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .Vav],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Tav, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Ayin, .Tav],
    [.Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal]
  ]
theorem v2_272_pair : verseCount .Hebrew v2_272 = 92 ∧ verseTotal .Hebrew v2_272 = 9923 := ⟨rfl, rfl⟩

/-- Jeremiah 44:10 (Pym 66, 4356). -/
def v2_273 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Dalet, .Kaf, .Alef, .Vav],
    [.Ayin, .Dalet],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Vav],
    [.Bet, .Tav, .Vav, .Resh, .Tav, .Yod],
    [.Vav, .Bet, .Het, .Qof, .Tav, .Yod],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Lamed, .Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_273_pair : verseCount .Hebrew v2_273 = 66 ∧ verseTotal .Hebrew v2_273 = 4356 := ⟨rfl, rfl⟩

/-- Jeremiah 44:11 (Pym 58, 3592). -/
def v2_274 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Bet, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_274_pair : verseCount .Hebrew v2_274 = 58 ∧ verseTotal .Hebrew v2_274 = 3592 := ⟨rfl, rfl⟩

/-- Jeremiah 44:12 (Pym 126, 8728). -/
def v2_275 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Qof, .Het, .Tav, .Yod],
    [.Alef, .Tav],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Shin, .Mem, .Vav],
    [.Pe, .Nun, .Yod, .He, .MemFinal],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Vav, .Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Yod, .Pe, .Lamed, .Vav],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Tav, .Mem, .Vav],
    [.Mem, .Qof, .Tet, .NunFinal],
    [.Vav, .Ayin, .Dalet],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Yod, .Mem, .Tav, .Vav],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Alef, .Lamed, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Vav, .Lamed, .Het, .Resh, .Pe, .He]
  ]
theorem v2_275_pair : verseCount .Hebrew v2_275 = 126 ∧ verseTotal .Hebrew v2_275 = 8728 := ⟨rfl, rfl⟩

/-- Jeremiah 44:13 (Pym 54, 4247). -/
def v2_276 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.He, .Yod, .Vav, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Pe, .Qof, .Dalet, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Bet, .Resh, .Ayin, .Bet],
    [.Vav, .Bet, .Dalet, .Bet, .Resh]
  ]
theorem v2_276_pair : verseCount .Hebrew v2_276 = 54 ∧ verseTotal .Hebrew v2_276 = 4247 := ⟨rfl, rfl⟩

/-- Jeremiah 44:14 (Pym 106, 7560). -/
def v2_277 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .He, .Yod, .He],
    [.Pe, .Lamed, .Yod, .Tet],
    [.Vav, .Shin, .Resh, .Yod, .Dalet],
    [.Lamed, .Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Shin, .Vav, .Bet],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.He, .Mem, .He],
    [.Mem, .Nun, .Shin, .Alef, .Yod, .MemFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Lamed, .Shin, .Vav, .Bet],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Shin, .MemFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Alef, .MemFinal],
    [.Pe, .Lamed, .Tet, .Yod, .MemFinal]
  ]
theorem v2_277_pair : verseCount .Hebrew v2_277 = 106 ∧ verseTotal .Hebrew v2_277 = 7560 := ⟨rfl, rfl⟩

/-- Jeremiah 44:15 (Pym 103, 6368). -/
def v2_278 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .Nun, .Vav],
    [.Alef, .Tav],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Yod, .Dalet, .Ayin, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Mem, .Qof, .Tet, .Resh, .Vav, .Tav],
    [.Nun, .Shin, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Het, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.He, .Ayin, .Mem, .Dalet, .Vav, .Tav],
    [.Qof, .He, .Lamed],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Pe, .Tav, .Resh, .Vav, .Samekh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_278_pair : verseCount .Hebrew v2_278 = 103 ∧ verseTotal .Hebrew v2_278 = 6368 := ⟨rfl, rfl⟩

/-- Jeremiah 44:16 (Pym 37, 2421). -/
def v2_279 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh, .Tav],
    [.Alef, .Lamed, .Yod, .Nun, .Vav],
    [.Bet, .Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Yod, .Nun, .Nun, .Vav],
    [.Shin, .Mem, .Ayin, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod, .KafFinal]
  ]
theorem v2_279_pair : verseCount .Hebrew v2_279 = 37 ∧ verseTotal .Hebrew v2_279 = 2421 := ⟨rfl, rfl⟩

/-- Jeremiah 44:17 (Pym 137, 8763). -/
def v2_280 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Shin, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Pe, .Yod, .Nun, .Vav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .Yod, .KafFinal],
    [.Lamed, .He],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Bet, .Tav, .Yod, .Nun, .Vav],
    [.Mem, .Lamed, .Kaf, .Yod, .Nun, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Nun, .Vav],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Vav, .Nun, .Shin, .Bet, .Ayin],
    [.Lamed, .Het, .MemFinal],
    [.Vav, .Nun, .He, .Yod, .He],
    [.Tet, .Vav, .Bet, .Yod, .MemFinal],
    [.Vav, .Resh, .Ayin, .He],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Nun, .Vav]
  ]
theorem v2_280_pair : verseCount .Hebrew v2_280 = 137 ∧ verseTotal .Hebrew v2_280 = 8763 := ⟨rfl, rfl⟩

/-- Jeremiah 44:18 (Pym 56, 3130). -/
def v2_281 : VerseOf .Hebrew := [
    [.Vav, .Mem, .NunFinal],
    [.Alef, .Zayin],
    [.Het, .Dalet, .Lamed, .Nun, .Vav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .He, .Samekh, .KafFinal],
    [.Lamed, .He],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.Het, .Samekh, .Resh, .Nun, .Vav],
    [.Kaf, .Lamed],
    [.Vav, .Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Tav, .Mem, .Nun, .Vav]
  ]
theorem v2_281_pair : verseCount .Hebrew v2_281 = 56 ∧ verseTotal .Hebrew v2_281 = 3130 := ⟨rfl, rfl⟩

/-- Jeremiah 44:19 (Pym 78, 3484). -/
def v2_282 : VerseOf .Hebrew := [
    [.Vav, .Kaf, .Yod],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Mem, .Qof, .Tet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Samekh, .KafFinal],
    [.Lamed, .He],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.He, .Mem, .Bet, .Lamed, .Ayin, .Dalet, .Yod],
    [.Alef, .Nun, .Shin, .Yod, .Nun, .Vav],
    [.Ayin, .Shin, .Yod, .Nun, .Vav],
    [.Lamed, .He],
    [.Kaf, .Vav, .Nun, .Yod, .MemFinal],
    [.Lamed, .He, .Ayin, .Tsadi, .Bet, .He],
    [.Vav, .He, .Samekh, .KafFinal],
    [.Lamed, .He],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal]
  ]
theorem v2_282_pair : verseCount .Hebrew v2_282 = 78 ∧ verseTotal .Hebrew v2_282 = 3484 := ⟨rfl, rfl⟩

/-- Jeremiah 44:20 (Pym 57, 2925). -/
def v2_283 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Bet, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.He, .Ayin, .Nun, .Yod, .MemFinal],
    [.Alef, .Tav, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_283_pair : verseCount .Hebrew v2_283 = 57 ∧ verseTotal .Hebrew v2_283 = 2925 := ⟨rfl, rfl⟩

/-- Jeremiah 44:21 (Pym 89, 6834). -/
def v2_284 : VerseOf .Hebrew := [
    [.He, .Lamed, .Vav, .Alef],
    [.Alef, .Tav],
    [.He, .Qof, .Tet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Tav, .MemFinal],
    [.Bet, .Ayin, .Resh, .Yod],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Vav, .Bet, .Het, .Tsadi, .Vav, .Tav],
    [.Yod, .Resh, .Vav, .Shin, .Lamed, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Alef, .Bet, .Vav, .Tav, .Yod, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .Kaf, .MemFinal],
    [.Vav, .Shin, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Tav, .MemFinal],
    [.Zayin, .Kaf, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tav, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Lamed, .Bet, .Vav]
  ]
theorem v2_284_pair : verseCount .Hebrew v2_284 = 89 ∧ verseTotal .Hebrew v2_284 = 6834 := ⟨rfl, rfl⟩

/-- Jeremiah 44:22 (Pym 90, 6130). -/
def v2_285 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Shin, .Alef, .Tav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Resh, .Ayin],
    [.Mem, .Ayin, .Lamed, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Tav, .Vav, .Ayin, .Bet, .Tav],
    [.Alef, .Shin, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .MemFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Alef, .Resh, .Tsadi, .Kaf, .MemFinal],
    [.Lamed, .Het, .Resh, .Bet, .He],
    [.Vav, .Lamed, .Shin, .Mem, .He],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Kaf, .He, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_285_pair : verseCount .Hebrew v2_285 = 90 ∧ verseTotal .Hebrew v2_285 = 6130 := ⟨rfl, rfl⟩

/-- Jeremiah 44:23 (Pym 97, 8196). -/
def v2_286 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Nun, .Yod],
    [.Alef, .Shin, .Resh],
    [.Qof, .Tet, .Resh, .Tav, .MemFinal],
    [.Vav, .Alef, .Shin, .Resh],
    [.Het, .Tet, .Alef, .Tav, .MemFinal],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Tav, .MemFinal],
    [.Bet, .Qof, .Vav, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Bet, .Tav, .Resh, .Tav, .Vav],
    [.Vav, .Bet, .Het, .Qof, .Tav, .Yod, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet, .Vav, .Tav, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Lamed, .Kaf, .Tav, .MemFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Qof, .Resh, .Alef, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.Kaf, .Yod, .Vav, .MemFinal],
    [.He, .Zayin, .He]
  ]
theorem v2_286_pair : verseCount .Hebrew v2_286 = 97 ∧ verseTotal .Hebrew v2_286 = 8196 := ⟨rfl, rfl⟩

/-- Jeremiah 44:24 (Pym 58, 3118). -/
def v2_287 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Ayin, .MemFinal],
    [.Vav, .Alef, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Nun, .Shin, .Yod, .MemFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_287_pair : verseCount .Hebrew v2_287 = 58 ∧ verseTotal .Hebrew v2_287 = 3118 := ⟨rfl, rfl⟩

/-- Jeremiah 44:25 (Pym 149, 11557). -/
def v2_288 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Alef, .Tav, .MemFinal],
    [.Vav, .Nun, .Shin, .Yod, .Kaf, .MemFinal],
    [.Vav, .Tav, .Dalet, .Bet, .Resh, .Nun, .He],
    [.Bet, .Pe, .Yod, .Kaf, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet, .Yod, .Kaf, .MemFinal],
    [.Mem, .Lamed, .Alef, .Tav, .MemFinal],
    [.Lamed, .Alef, .Mem, .Resh],
    [.Ayin, .Shin, .He],
    [.Nun, .Ayin, .Shin, .He],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Yod, .Nun, .Vav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Dalet, .Resh, .Nun, .Vav],
    [.Lamed, .Qof, .Tet, .Resh],
    [.Lamed, .Mem, .Lamed, .Kaf, .Tav],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .He, .Samekh, .KafFinal],
    [.Lamed, .He],
    [.Nun, .Samekh, .Kaf, .Yod, .MemFinal],
    [.He, .Qof, .Yod, .MemFinal],
    [.Tav, .Qof, .Yod, .Mem, .Nun, .He],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal],
    [.Vav, .Ayin, .Shin, .He],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Alef, .Tav],
    [.Nun, .Dalet, .Resh, .Yod, .Kaf, .MemFinal]
  ]
theorem v2_288_pair : verseCount .Hebrew v2_288 = 149 ∧ verseTotal .Hebrew v2_288 = 11557 := ⟨rfl, rfl⟩

/-- Jeremiah 44:26 (Pym 115, 5890). -/
def v2_289 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Lamed],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Yod, .Shin, .Bet, .Yod, .MemFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Bet, .Shin, .Mem, .Yod],
    [.He, .Gimel, .Dalet, .Vav, .Lamed],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .He, .Yod, .He],
    [.Ayin, .Vav, .Dalet],
    [.Shin, .Mem, .Yod],
    [.Nun, .Qof, .Resh, .Alef],
    [.Bet, .Pe, .Yod],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Mem, .Resh],
    [.Het, .Yod],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_289_pair : verseCount .Hebrew v2_289 = 115 ∧ verseTotal .Hebrew v2_289 = 5890 := ⟨rfl, rfl⟩

/-- Jeremiah 44:27 (Pym 66, 4147). -/
def v2_290 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Shin, .Qof, .Dalet],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He],
    [.Vav, .Lamed, .Alef],
    [.Lamed, .Tet, .Vav, .Bet, .He],
    [.Vav, .Tav, .Mem, .Vav],
    [.Kaf, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Het, .Resh, .Bet],
    [.Vav, .Bet, .Resh, .Ayin, .Bet],
    [.Ayin, .Dalet],
    [.Kaf, .Lamed, .Vav, .Tav, .MemFinal]
  ]
theorem v2_290_pair : verseCount .Hebrew v2_290 = 66 ∧ verseTotal .Hebrew v2_290 = 4147 := ⟨rfl, rfl⟩

/-- Jeremiah 44:28 (Pym 93, 5703). -/
def v2_291 : VerseOf .Hebrew := [
    [.Vav, .Pe, .Lamed, .Yod, .Tet, .Yod],
    [.Het, .Resh, .Bet],
    [.Yod, .Shin, .Bet, .Vav, .NunFinal],
    [.Mem, .NunFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Resh, .TsadiFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Mem, .Tav, .Yod],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Vav, .Yod, .Dalet, .Ayin, .Vav],
    [.Kaf, .Lamed],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.He, .Bet, .Alef, .Yod, .MemFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Gimel, .Vav, .Resh],
    [.Shin, .MemFinal],
    [.Dalet, .Bet, .Resh],
    [.Mem, .Yod],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Mem, .He, .MemFinal]
  ]
theorem v2_291_pair : verseCount .Hebrew v2_291 = 93 ∧ verseTotal .Hebrew v2_291 = 5703 := ⟨rfl, rfl⟩

/-- Jeremiah 44:29 (Pym 70, 3382). -/
def v2_292 : VerseOf .Hebrew := [
    [.Vav, .Zayin, .Alef, .Tav],
    [.Lamed, .Kaf, .MemFinal],
    [.He, .Alef, .Vav, .Tav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Pe, .Qof, .Dalet],
    [.Alef, .Nun, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Qof, .Vav, .MemFinal],
    [.He, .Zayin, .He],
    [.Lamed, .Mem, .Ayin, .NunFinal],
    [.Tav, .Dalet, .Ayin, .Vav],
    [.Kaf, .Yod],
    [.Qof, .Vav, .MemFinal],
    [.Yod, .Qof, .Vav, .Mem, .Vav],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He]
  ]
theorem v2_292_pair : verseCount .Hebrew v2_292 = 70 ∧ verseTotal .Hebrew v2_292 = 3382 := ⟨rfl, rfl⟩

/-- Jeremiah 44:30 (Pym 110, 7179). -/
def v2_293 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .Nun, .Yod],
    [.Nun, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Pe, .Resh, .Ayin, .He],
    [.Het, .Pe, .Resh, .Ayin],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Alef, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Nun, .Tav, .Tav, .Yod],
    [.Alef, .Tav],
    [.Tsadi, .Dalet, .Qof, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Alef, .Yod, .Bet, .Vav],
    [.Vav, .Mem, .Bet, .Qof, .Shin],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v2_293_pair : verseCount .Hebrew v2_293 = 110 ∧ verseTotal .Hebrew v2_293 = 7179 := ⟨rfl, rfl⟩

/-- Jeremiah 45:1 (Pym 102, 5837). -/
def v2_294 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Bet, .Resh, .Vav, .KafFinal],
    [.Bet, .NunFinal],
    [.Nun, .Resh, .Yod, .He],
    [.Bet, .Kaf, .Tav, .Bet, .Vav],
    [.Alef, .Tav],
    [.He, .Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.He, .Alef, .Lamed, .He],
    [.Ayin, .Lamed],
    [.Samekh, .Pe, .Resh],
    [.Mem, .Pe, .Yod],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.Bet, .Shin, .Nun, .He],
    [.He, .Resh, .Bet, .Ayin, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He],
    [.Lamed, .Alef, .Mem, .Resh]
  ]
theorem v2_294_pair : verseCount .Hebrew v2_294 = 102 ∧ verseTotal .Hebrew v2_294 = 5837 := ⟨rfl, rfl⟩

/-- Jeremiah 45:2 (Pym 26, 1237). -/
def v2_295 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Bet, .Resh, .Vav, .KafFinal]
  ]
theorem v2_295_pair : verseCount .Hebrew v2_295 = 26 ∧ verseTotal .Hebrew v2_295 = 1237 := ⟨rfl, rfl⟩

/-- Jeremiah 45:3 (Pym 55, 2848). -/
def v2_296 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh, .Tav],
    [.Alef, .Vav, .Yod],
    [.Nun, .Alef],
    [.Lamed, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Samekh, .PeFinal],
    [.Yod, .He, .Vav, .He],
    [.Yod, .Gimel, .Vav, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Kaf, .Alef, .Bet, .Yod],
    [.Yod, .Gimel, .Ayin, .Tav, .Yod],
    [.Bet, .Alef, .Nun, .Het, .Tav, .Yod],
    [.Vav, .Mem, .Nun, .Vav, .Het, .He],
    [.Lamed, .Alef],
    [.Mem, .Tsadi, .Alef, .Tav, .Yod]
  ]
theorem v2_296_pair : verseCount .Hebrew v2_296 = 55 ∧ verseTotal .Hebrew v2_296 = 2848 := ⟨rfl, rfl⟩

/-- Jeremiah 45:4 (Pym 65, 5391). -/
def v2_297 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Tav, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Bet, .Nun, .Yod, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.He, .Resh, .Samekh],
    [.Vav, .Alef, .Tav],
    [.Alef, .Shin, .Resh],
    [.Nun, .Tet, .Ayin, .Tav, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Tav, .Shin],
    [.Vav, .Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.He, .Yod, .Alef]
  ]
theorem v2_297_pair : verseCount .Hebrew v2_297 = 65 ∧ verseTotal .Hebrew v2_297 = 5391 := ⟨rfl, rfl⟩

/-- Jeremiah 45:5 (Pym 83, 7971). -/
def v2_298 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Tav, .Bet, .Qof, .Shin],
    [.Lamed, .KafFinal],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Qof, .Shin],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Nun, .Tav, .Tav, .Yod],
    [.Lamed, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .KafFinal],
    [.Lamed, .Shin, .Lamed, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.He, .Mem, .Qof, .Mem, .Vav, .Tav],
    [.Alef, .Shin, .Resh],
    [.Tav, .Lamed, .KafFinal],
    [.Shin, .MemFinal]
  ]
theorem v2_298_pair : verseCount .Hebrew v2_298 = 83 ∧ verseTotal .Hebrew v2_298 = 7971 := ⟨rfl, rfl⟩

/-- Jeremiah 46:1 (Pym 33, 1287). -/
def v2_299 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal]
  ]
theorem v2_299_pair : verseCount .Hebrew v2_299 = 33 ∧ verseTotal .Hebrew v2_299 = 1287 := ⟨rfl, rfl⟩

/-- Jeremiah 46:2 (Pym 102, 6989). -/
def v2_300 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Het, .Yod, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Nun, .Kaf, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Ayin, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Bet, .Kaf, .Resh, .Kaf, .Mem, .Shin],
    [.Alef, .Shin, .Resh],
    [.He, .Kaf, .He],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Bet, .Shin, .Nun, .Tav],
    [.He, .Resh, .Bet, .Yod, .Ayin, .Yod, .Tav],
    [.Lamed, .Yod, .He, .Vav, .Yod, .Qof, .Yod, .MemFinal],
    [.Bet, .NunFinal],
    [.Yod, .Alef, .Shin, .Yod, .He, .Vav],
    [.Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .Dalet, .He]
  ]
theorem v2_300_pair : verseCount .Hebrew v2_300 = 102 ∧ verseTotal .Hebrew v2_300 = 6989 := ⟨rfl, rfl⟩

/-- Jeremiah 46:3 (Pym 21, 1008). -/
def v2_301 : VerseOf .Hebrew := [
    [.Ayin, .Resh, .Kaf, .Vav],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Tsadi, .Nun, .He],
    [.Vav, .Gimel, .Shin, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_301_pair : verseCount .Hebrew v2_301 = 21 ∧ verseTotal .Hebrew v2_301 = 1008 := ⟨rfl, rfl⟩

/-- Jeremiah 46:4 (Pym 54, 3576). -/
def v2_302 : VerseOf .Hebrew := [
    [.Alef, .Samekh, .Resh, .Vav],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed, .Vav],
    [.He, .Pe, .Resh, .Shin, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .Yod, .Tsadi, .Bet, .Vav],
    [.Bet, .Kaf, .Vav, .Bet, .Ayin, .Yod, .MemFinal],
    [.Mem, .Resh, .Qof, .Vav],
    [.He, .Resh, .Mem, .Het, .Yod, .MemFinal],
    [.Lamed, .Bet, .Shin, .Vav],
    [.He, .Samekh, .Resh, .Yod, .Nun, .Tav]
  ]
theorem v2_302_pair : verseCount .Hebrew v2_302 = 54 ∧ verseTotal .Hebrew v2_302 = 3576 := ⟨rfl, rfl⟩

/-- Jeremiah 46:5 (Pym 68, 3271). -/
def v2_303 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.He, .Mem, .He],
    [.Het, .Tav, .Yod, .MemFinal],
    [.Nun, .Samekh, .Gimel, .Yod, .MemFinal],
    [.Alef, .Het, .Vav, .Resh],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .Yod, .He, .MemFinal],
    [.Yod, .Kaf, .Tav, .Vav],
    [.Vav, .Mem, .Nun, .Vav, .Samekh],
    [.Nun, .Samekh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Pe, .Nun, .Vav],
    [.Mem, .Gimel, .Vav, .Resh],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_303_pair : verseCount .Hebrew v2_303 = 68 ∧ verseTotal .Hebrew v2_303 = 3271 := ⟨rfl, rfl⟩

/-- Jeremiah 46:6 (Pym 45, 2442). -/
def v2_304 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Nun, .Vav, .Samekh],
    [.He, .Qof, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Mem, .Lamed, .Tet],
    [.He, .Gimel, .Bet, .Vav, .Resh],
    [.Tsadi, .Pe, .Vav, .Nun, .He],
    [.Ayin, .Lamed],
    [.Yod, .Dalet],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Vav, .Nun, .Pe, .Lamed, .Vav]
  ]
theorem v2_304_pair : verseCount .Hebrew v2_304 = 45 ∧ verseTotal .Hebrew v2_304 = 2442 := ⟨rfl, rfl⟩

/-- Jeremiah 46:7 (Pym 29, 1984). -/
def v2_305 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Zayin, .He],
    [.Kaf, .Yod, .Alef, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Kaf, .Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Mem, .Yod, .Mem, .Yod, .Vav]
  ]
theorem v2_305_pair : verseCount .Hebrew v2_305 = 29 ∧ verseTotal .Hebrew v2_305 = 1984 := ⟨rfl, rfl⟩

/-- Jeremiah 46:8 (Pym 60, 3669). -/
def v2_306 : VerseOf .Hebrew := [
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod, .Alef, .Resh],
    [.Yod, .Ayin, .Lamed, .He],
    [.Vav, .Kaf, .Nun, .He, .Resh, .Vav, .Tav],
    [.Yod, .Tav, .Gimel, .Ayin, .Shin, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Ayin, .Lamed, .He],
    [.Alef, .Kaf, .Samekh, .He],
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Bet, .Yod, .Dalet, .He],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .He]
  ]
theorem v2_306_pair : verseCount .Hebrew v2_306 = 60 ∧ verseTotal .Hebrew v2_306 = 3669 := ⟨rfl, rfl⟩

/-- Jeremiah 46:9 (Pym 63, 4605). -/
def v2_307 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Vav],
    [.He, .Samekh, .Vav, .Samekh, .Yod, .MemFinal],
    [.Vav, .He, .Tav, .He, .Lamed, .Lamed, .Vav],
    [.He, .Resh, .Kaf, .Bet],
    [.Vav, .Yod, .Tsadi, .Alef, .Vav],
    [.He, .Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Kaf, .Vav, .Shin],
    [.Vav, .Pe, .Vav, .Tet],
    [.Tav, .Pe, .Shin, .Yod],
    [.Mem, .Gimel, .NunFinal],
    [.Vav, .Lamed, .Vav, .Dalet, .Yod, .MemFinal],
    [.Tav, .Pe, .Shin, .Yod],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Qof, .Shin, .Tav]
  ]
theorem v2_307_pair : verseCount .Hebrew v2_307 = 63 ∧ verseTotal .Hebrew v2_307 = 4605 := ⟨rfl, rfl⟩

/-- Jeremiah 46:10 (Pym 97, 5074). -/
def v2_308 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Yod, .Vav, .MemFinal],
    [.Nun, .Qof, .Mem, .He],
    [.Lamed, .He, .Nun, .Qof, .MemFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .Vav],
    [.Vav, .Alef, .Kaf, .Lamed, .He],
    [.Het, .Resh, .Bet],
    [.Vav, .Shin, .Bet, .Ayin, .He],
    [.Vav, .Resh, .Vav, .Tav, .He],
    [.Mem, .Dalet, .Mem, .MemFinal],
    [.Kaf, .Yod],
    [.Zayin, .Bet, .Het],
    [.Lamed, .Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal],
    [.Alef, .Lamed],
    [.Nun, .He, .Resh],
    [.Pe, .Resh, .Tav]
  ]
theorem v2_308_pair : verseCount .Hebrew v2_308 = 97 ∧ verseTotal .Hebrew v2_308 = 5074 := ⟨rfl, rfl⟩

/-- Jeremiah 46:11 (Pym 50, 4528). -/
def v2_309 : VerseOf .Hebrew := [
    [.Ayin, .Lamed, .Yod],
    [.Gimel, .Lamed, .Ayin, .Dalet],
    [.Vav, .Qof, .Het, .Yod],
    [.Tsadi, .Resh, .Yod],
    [.Bet, .Tav, .Vav, .Lamed, .Tav],
    [.Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Lamed, .Shin, .Vav, .Alef],
    [.He, .Resh, .Bet, .Yod, .Tav, .Yod],
    [.Resh, .Pe, .Alef, .Vav, .Tav],
    [.Tav, .Ayin, .Lamed, .He],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .KafFinal]
  ]
theorem v2_309_pair : verseCount .Hebrew v2_309 = 50 ∧ verseTotal .Hebrew v2_309 = 4528 := ⟨rfl, rfl⟩

/-- Jeremiah 46:12 (Pym 56, 3002). -/
def v2_310 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Gimel, .Vav, .Yod, .MemFinal],
    [.Qof, .Lamed, .Vav, .Nun, .KafFinal],
    [.Vav, .Tsadi, .Vav, .Het, .Tav, .KafFinal],
    [.Mem, .Lamed, .Alef, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Kaf, .Yod],
    [.Gimel, .Bet, .Vav, .Resh],
    [.Bet, .Gimel, .Bet, .Vav, .Resh],
    [.Kaf, .Shin, .Lamed, .Vav],
    [.Yod, .Het, .Dalet, .Yod, .Vav],
    [.Nun, .Pe, .Lamed, .Vav],
    [.Shin, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v2_310_pair : verseCount .Hebrew v2_310 = 56 ∧ verseTotal .Hebrew v2_310 = 3002 := ⟨rfl, rfl⟩

/-- Jeremiah 46:13 (Pym 61, 3583). -/
def v2_311 : VerseOf .Hebrew := [
    [.He, .Dalet, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Lamed, .He, .Kaf, .Vav, .Tav],
    [.Alef, .Tav],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal]
  ]
theorem v2_311_pair : verseCount .Hebrew v2_311 = 61 ∧ verseTotal .Hebrew v2_311 = 3583 := ⟨rfl, rfl⟩

/-- Jeremiah 46:14 (Pym 72, 3400). -/
def v2_312 : VerseOf .Hebrew := [
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Bet, .Mem, .Gimel, .Dalet, .Vav, .Lamed],
    [.Vav, .He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Bet, .Nun, .PeFinal],
    [.Vav, .Bet, .Tav, .Het, .Pe, .Nun, .Het, .Samekh],
    [.Alef, .Mem, .Resh, .Vav],
    [.He, .Tav, .Yod, .Tsadi, .Bet],
    [.Vav, .He, .Kaf, .NunFinal],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Alef, .Kaf, .Lamed, .He],
    [.Het, .Resh, .Bet],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .KafFinal]
  ]
theorem v2_312_pair : verseCount .Hebrew v2_312 = 72 ∧ verseTotal .Hebrew v2_312 = 3400 := ⟨rfl, rfl⟩

/-- Jeremiah 46:15 (Pym 29, 857). -/
def v2_313 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Nun, .Samekh, .Het, .PeFinal],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .He, .Vav, .He],
    [.He, .Dalet, .Pe, .Vav]
  ]
theorem v2_313_pair : verseCount .Hebrew v2_313 = 29 ∧ verseTotal .Hebrew v2_313 = 857 := ⟨rfl, rfl⟩

/-- Jeremiah 46:16 (Pym 68, 3698). -/
def v2_314 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet, .He],
    [.Kaf, .Vav, .Shin, .Lamed],
    [.Gimel, .MemFinal],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Alef, .Lamed],
    [.Resh, .Ayin, .He, .Vav],
    [.Vav, .Yod, .Alef, .Mem, .Resh, .Vav],
    [.Qof, .Vav, .Mem, .He],
    [.Vav, .Nun, .Shin, .Bet, .He],
    [.Alef, .Lamed],
    [.Ayin, .Mem, .Nun, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Lamed, .Dalet, .Tav, .Nun, .Vav],
    [.Mem, .Pe, .Nun, .Yod],
    [.Het, .Resh, .Bet],
    [.He, .Yod, .Vav, .Nun, .He]
  ]
theorem v2_314_pair : verseCount .Hebrew v2_314 = 68 ∧ verseTotal .Hebrew v2_314 = 3698 := ⟨rfl, rfl⟩

/-- Jeremiah 46:17 (Pym 32, 2241). -/
def v2_315 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef, .Vav],
    [.Shin, .MemFinal],
    [.Pe, .Resh, .Ayin, .He],
    [.Mem, .Lamed, .KafFinal],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Shin, .Alef, .Vav, .NunFinal],
    [.He, .Ayin, .Bet, .Yod, .Resh],
    [.He, .Mem, .Vav, .Ayin, .Dalet]
  ]
theorem v2_315_pair : verseCount .Hebrew v2_315 = 32 ∧ verseTotal .Hebrew v2_315 = 2241 := ⟨rfl, rfl⟩

/-- Jeremiah 46:18 (Pym 49, 2438). -/
def v2_316 : VerseOf .Hebrew := [
    [.Het, .Yod],
    [.Alef, .Nun, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav],
    [.Kaf, .Yod],
    [.Kaf, .Tav, .Bet, .Vav, .Resh],
    [.Bet, .He, .Resh, .Yod, .MemFinal],
    [.Vav, .Kaf, .Kaf, .Resh, .Mem, .Lamed],
    [.Bet, .Yod, .MemFinal],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v2_316_pair : verseCount .Hebrew v2_316 = 49 ∧ verseTotal .Hebrew v2_316 = 2438 := ⟨rfl, rfl⟩

/-- Jeremiah 46:19 (Pym 49, 3959). -/
def v2_317 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .Yod],
    [.Gimel, .Vav, .Lamed, .He],
    [.Ayin, .Shin, .Yod],
    [.Lamed, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Nun, .PeFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Tav, .He, .Yod, .He],
    [.Vav, .Nun, .Tsadi, .Tav, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet]
  ]
theorem v2_317_pair : verseCount .Hebrew v2_317 = 49 ∧ verseTotal .Hebrew v2_317 = 3959 := ⟨rfl, rfl⟩

/-- Jeremiah 46:20 (Pym 27, 1340). -/
def v2_318 : VerseOf .Hebrew := [
    [.Ayin, .Gimel, .Lamed, .He],
    [.Yod, .Pe, .He],
    [.Pe, .Yod, .He],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Qof, .Resh, .TsadiFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Bet, .Alef],
    [.Bet, .Alef]
  ]
theorem v2_318_pair : verseCount .Hebrew v2_318 = 27 ∧ verseTotal .Hebrew v2_318 = 1340 := ⟨rfl, rfl⟩

/-- Jeremiah 46:21 (Pym 69, 3324). -/
def v2_319 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Shin, .Kaf, .Resh, .Yod, .He],
    [.Bet, .Qof, .Resh, .Bet, .He],
    [.Kaf, .Ayin, .Gimel, .Lamed, .Yod],
    [.Mem, .Resh, .Bet, .Qof],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.He, .Mem, .He],
    [.He, .Pe, .Nun, .Vav],
    [.Nun, .Samekh, .Vav],
    [.Yod, .Het, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Yod, .Dalet, .MemFinal],
    [.Bet, .Alef],
    [.Ayin, .Lamed, .Yod, .He, .MemFinal],
    [.Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal]
  ]
theorem v2_319_pair : verseCount .Hebrew v2_319 = 69 ∧ verseTotal .Hebrew v2_319 = 3324 := ⟨rfl, rfl⟩

/-- Jeremiah 46:22 (Pym 43, 1786). -/
def v2_320 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed, .He],
    [.Kaf, .Nun, .Het, .Shin],
    [.Yod, .Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Bet, .Het, .Yod, .Lamed],
    [.Yod, .Lamed, .Kaf, .Vav],
    [.Vav, .Bet, .Qof, .Resh, .Dalet, .Mem, .Vav, .Tav],
    [.Bet, .Alef, .Vav],
    [.Lamed, .He],
    [.Kaf, .Het, .Tet, .Bet, .Yod],
    [.Ayin, .Tsadi, .Yod, .MemFinal]
  ]
theorem v2_320_pair : verseCount .Hebrew v2_320 = 43 ∧ verseTotal .Hebrew v2_320 = 1786 := ⟨rfl, rfl⟩

/-- Jeremiah 46:23 (Pym 44, 2415). -/
def v2_321 : VerseOf .Hebrew := [
    [.Kaf, .Resh, .Tav, .Vav],
    [.Yod, .Ayin, .Resh, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Het, .Qof, .Resh],
    [.Kaf, .Yod],
    [.Resh, .Bet, .Vav],
    [.Mem, .Alef, .Resh, .Bet, .He],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Lamed, .He, .MemFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v2_321_pair : verseCount .Hebrew v2_321 = 44 ∧ verseTotal .Hebrew v2_321 = 2415 := ⟨rfl, rfl⟩

/-- Jeremiah 46:24 (Pym 25, 1961). -/
def v2_322 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Shin, .He],
    [.Bet, .Tav],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.Ayin, .MemFinal],
    [.Tsadi, .Pe, .Vav, .NunFinal]
  ]
theorem v2_322_pair : verseCount .Hebrew v2_322 = 25 ∧ verseTotal .Hebrew v2_322 = 1961 := ⟨rfl, rfl⟩

/-- Jeremiah 46:25 (Pym 87, 3841). -/
def v2_323 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Nun, .Nun, .Yod],
    [.Pe, .Vav, .Qof, .Dalet],
    [.Alef, .Lamed],
    [.Alef, .Mem, .Vav, .NunFinal],
    [.Mem, .Nun, .Alef],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Lamed, .Kaf, .Yod, .He],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Resh, .Ayin, .He],
    [.Vav, .Ayin, .Lamed],
    [.He, .Bet, .Tet, .Het, .Yod, .MemFinal],
    [.Bet, .Vav]
  ]
theorem v2_323_pair : verseCount .Hebrew v2_323 = 87 ∧ verseTotal .Hebrew v2_323 = 3841 := ⟨rfl, rfl⟩

/-- Jeremiah 46:26 (Pym 71, 4083). -/
def v2_324 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Tav, .Tav, .Yod, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Bet, .Qof, .Shin, .Yod],
    [.Nun, .Pe, .Shin, .MemFinal],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Nun, .Bet, .Vav, .Kaf, .Dalet, .Resh, .Alef, .Tsadi, .Resh],
    [.Mem, .Lamed, .KafFinal],
    [.Bet, .Bet, .Lamed],
    [.Vav, .Bet, .Yod, .Dalet],
    [.Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Tav, .Shin, .Kaf, .NunFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Qof, .Dalet, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_324_pair : verseCount .Hebrew v2_324 = 71 ∧ verseTotal .Hebrew v2_324 = 4083 := ⟨rfl, rfl⟩

/-- Jeremiah 46:27 (Pym 86, 6677). -/
def v2_325 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Het, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Kaf, .Yod],
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Vav, .Shin, .Ayin, .KafFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Alef, .Tav],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet],
    [.Yod, .Ayin, .Qof, .Vav, .Bet],
    [.Vav, .Shin, .Qof, .Tet],
    [.Vav, .Shin, .Alef, .Nun, .NunFinal],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet]
  ]
theorem v2_325_pair : verseCount .Hebrew v2_325 = 86 ∧ verseTotal .Hebrew v2_325 = 6677 := ⟨rfl, rfl⟩

/-- Jeremiah 46:28 (Pym 96, 6232). -/
def v2_326 : VerseOf .Hebrew := [
    [.Alef, .Tav, .He],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Yod, .Ayin, .Qof, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Alef, .Tav, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Lamed, .He],
    [.Bet, .Kaf, .Lamed],
    [.He, .Gimel, .Vav, .Yod, .MemFinal],
    [.Alef, .Shin, .Resh],
    [.He, .Dalet, .Het, .Tav, .Yod, .KafFinal],
    [.Shin, .Mem, .He],
    [.Vav, .Alef, .Tav, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Shin, .He],
    [.Kaf, .Lamed, .He],
    [.Vav, .Yod, .Samekh, .Resh, .Tav, .Yod, .KafFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Vav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Alef, .Nun, .Qof, .KafFinal]
  ]
theorem v2_326_pair : verseCount .Hebrew v2_326 = 96 ∧ verseTotal .Hebrew v2_326 = 6232 := ⟨rfl, rfl⟩

/-- Jeremiah 47:1 (Pym 50, 3138). -/
def v2_327 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.He, .Yod, .He],
    [.Dalet, .Bet, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.Yod, .Resh, .Mem, .Yod, .He, .Vav],
    [.He, .Nun, .Bet, .Yod, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Yod, .Kaf, .He],
    [.Pe, .Resh, .Ayin, .He],
    [.Alef, .Tav],
    [.Ayin, .Zayin, .He]
  ]
theorem v2_327_pair : verseCount .Hebrew v2_327 = 50 ∧ verseTotal .Hebrew v2_327 = 3138 := ⟨rfl, rfl⟩

/-- Jeremiah 47:2 (Pym 85, 3787). -/
def v2_328 : VerseOf .Hebrew := [
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod, .MemFinal],
    [.Mem, .Tsadi, .Pe, .Vav, .NunFinal],
    [.Vav, .He, .Yod, .Vav],
    [.Lamed, .Nun, .Het, .Lamed],
    [.Shin, .Vav, .Tet, .PeFinal],
    [.Vav, .Yod, .Shin, .Tet, .Pe, .Vav],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .Lamed, .Vav, .Alef, .He],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Yod, .Shin, .Bet, .Yod],
    [.Bet, .He],
    [.Vav, .Zayin, .Ayin, .Qof, .Vav],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Vav, .He, .Yod, .Lamed, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Vav, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v2_328_pair : verseCount .Hebrew v2_328 = 85 ∧ verseTotal .Hebrew v2_328 = 3787 := ⟨rfl, rfl⟩

/-- Jeremiah 47:3 (Pym 64, 4145). -/
def v2_329 : VerseOf .Hebrew := [
    [.Mem, .Qof, .Vav, .Lamed],
    [.Shin, .Ayin, .Tet, .Tav],
    [.Pe, .Resh, .Samekh, .Vav, .Tav],
    [.Alef, .Bet, .Yod, .Resh, .Yod, .Vav],
    [.Mem, .Resh, .Ayin, .Shin],
    [.Lamed, .Resh, .Kaf, .Bet, .Vav],
    [.He, .Mem, .Vav, .NunFinal],
    [.Gimel, .Lamed, .Gimel, .Lamed, .Yod, .Vav],
    [.Lamed, .Alef],
    [.He, .Pe, .Nun, .Vav],
    [.Alef, .Bet, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Mem, .Resh, .Pe, .Yod, .Vav, .NunFinal],
    [.Yod, .Dalet, .Yod, .MemFinal]
  ]
theorem v2_329_pair : verseCount .Hebrew v2_329 = 64 ∧ verseTotal .Hebrew v2_329 = 4145 := ⟨rfl, rfl⟩

/-- Jeremiah 47:4 (Pym 78, 7099). -/
def v2_330 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .Bet, .Alef],
    [.Lamed, .Shin, .Dalet, .Vav, .Dalet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Lamed, .He, .Kaf, .Resh, .Yod, .Tav],
    [.Lamed, .Tsadi, .Resh],
    [.Vav, .Lamed, .Tsadi, .Yod, .Dalet, .Vav, .NunFinal],
    [.Kaf, .Lamed],
    [.Shin, .Resh, .Yod, .Dalet],
    [.Ayin, .Zayin, .Resh],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Pe, .Lamed, .Shin, .Tav, .Yod, .MemFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Alef, .Yod],
    [.Kaf, .Pe, .Tav, .Vav, .Resh]
  ]
theorem v2_330_pair : verseCount .Hebrew v2_330 = 78 ∧ verseTotal .Hebrew v2_330 = 7099 := ⟨rfl, rfl⟩

/-- Jeremiah 47:5 (Pym 44, 3932). -/
def v2_331 : VerseOf .Hebrew := [
    [.Bet, .Alef, .He],
    [.Qof, .Resh, .Het, .He],
    [.Alef, .Lamed],
    [.Ayin, .Zayin, .He],
    [.Nun, .Dalet, .Mem, .Tav, .He],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Shin, .Alef, .Resh, .Yod, .Tav],
    [.Ayin, .Mem, .Qof, .MemFinal],
    [.Ayin, .Dalet],
    [.Mem, .Tav, .Yod],
    [.Tav, .Tav, .Gimel, .Vav, .Dalet, .Dalet, .Yod]
  ]
theorem v2_331_pair : verseCount .Hebrew v2_331 = 44 ∧ verseTotal .Hebrew v2_331 = 3932 := ⟨rfl, rfl⟩

/-- Jeremiah 47:6 (Pym 43, 2492). -/
def v2_332 : VerseOf .Hebrew := [
    [.He, .Vav, .Yod],
    [.Het, .Resh, .Bet],
    [.Lamed, .Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.Alef, .Nun, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Qof, .Tet, .Yod],
    [.He, .Alef, .Samekh, .Pe, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Resh, .KafFinal],
    [.He, .Resh, .Gimel, .Ayin, .Yod],
    [.Vav, .Dalet, .Mem, .Yod]
  ]
theorem v2_332_pair : verseCount .Hebrew v2_332 = 43 ∧ verseTotal .Hebrew v2_332 = 2492 := ⟨rfl, rfl⟩

/-- Jeremiah 47:7 (Pym 41, 2151). -/
def v2_333 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Shin, .Qof, .Tet, .Yod],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Tsadi, .Vav, .He],
    [.Lamed, .He],
    [.Alef, .Lamed],
    [.Alef, .Shin, .Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Het, .Vav, .PeFinal],
    [.He, .Yod, .MemFinal],
    [.Shin, .MemFinal],
    [.Yod, .Ayin, .Dalet, .He]
  ]
theorem v2_333_pair : verseCount .Hebrew v2_333 = 41 ∧ verseTotal .Hebrew v2_333 = 2151 := ⟨rfl, rfl⟩

/-- Jeremiah 48:1 (Pym 72, 4192). -/
def v2_334 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Alef, .Lamed, .He, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.He, .Vav, .Yod],
    [.Alef, .Lamed],
    [.Nun, .Bet, .Vav],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet, .He],
    [.He, .Bet, .Yod, .Shin, .He],
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal],
    [.He, .Bet, .Yod, .Shin, .He],
    [.He, .Mem, .Shin, .Gimel, .Bet],
    [.Vav, .Het, .Tav, .He]
  ]
theorem v2_334_pair : verseCount .Hebrew v2_334 = 72 ∧ verseTotal .Hebrew v2_334 = 4192 := ⟨rfl, rfl⟩

/-- Jeremiah 48:2 (Pym 67, 4485). -/
def v2_335 : VerseOf .Hebrew := [
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Tav, .He, .Lamed, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Het, .Shin, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Resh, .Ayin, .He],
    [.Lamed, .Kaf, .Vav],
    [.Vav, .Nun, .Kaf, .Resh, .Yod, .Tav, .Nun, .He],
    [.Mem, .Gimel, .Vav, .Yod],
    [.Gimel, .MemFinal],
    [.Mem, .Dalet, .Mem, .NunFinal],
    [.Tav, .Dalet, .Mem, .Yod],
    [.Alef, .Het, .Resh, .Yod, .KafFinal],
    [.Tav, .Lamed, .KafFinal],
    [.Het, .Resh, .Bet]
  ]
theorem v2_335_pair : verseCount .Hebrew v2_335 = 67 ∧ verseTotal .Hebrew v2_335 = 4485 := ⟨rfl, rfl⟩

/-- Jeremiah 48:3 (Pym 24, 1610). -/
def v2_336 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Tsadi, .Ayin, .Qof, .He],
    [.Mem, .Het, .Resh, .Vav, .Nun, .Yod, .MemFinal],
    [.Shin, .Dalet],
    [.Vav, .Shin, .Bet, .Resh],
    [.Gimel, .Dalet, .Vav, .Lamed]
  ]
theorem v2_336_pair : verseCount .Hebrew v2_336 = 24 ∧ verseTotal .Hebrew v2_336 = 1610 := ⟨rfl, rfl⟩

/-- Jeremiah 48:4 (Pym 25, 1600). -/
def v2_337 : VerseOf .Hebrew := [
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Shin, .Mem, .Yod, .Ayin, .Vav],
    [.Zayin, .Ayin, .Qof, .He],
    [.Tsadi, .Ayin, .Vav, .Resh, .Yod, .He]
  ]
theorem v2_337_pair : verseCount .Hebrew v2_337 = 25 ∧ verseTotal .Hebrew v2_337 = 1600 := ⟨rfl, rfl⟩

/-- Jeremiah 48:5 (Pym 49, 3279). -/
def v2_338 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Mem, .Ayin, .Lamed, .He],
    [.He, .Lamed, .Het, .Vav, .Tav],
    [.Bet, .Bet, .Kaf, .Yod],
    [.Yod, .Ayin, .Lamed, .He],
    [.Bet, .Kaf, .Yod],
    [.Kaf, .Yod],
    [.Bet, .Mem, .Vav, .Resh, .Dalet],
    [.Het, .Vav, .Resh, .Nun, .Yod, .MemFinal],
    [.Tsadi, .Resh, .Yod],
    [.Tsadi, .Ayin, .Qof, .Tav],
    [.Shin, .Bet, .Resh],
    [.Shin, .Mem, .Ayin, .Vav]
  ]
theorem v2_338_pair : verseCount .Hebrew v2_338 = 49 ∧ verseTotal .Hebrew v2_338 = 3279 := ⟨rfl, rfl⟩

/-- Jeremiah 48:6 (Pym 30, 1991). -/
def v2_339 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Vav],
    [.Mem, .Lamed, .Tet, .Vav],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Vav, .Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Kaf, .Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Bet, .Mem, .Dalet, .Bet, .Resh]
  ]
theorem v2_339_pair : verseCount .Hebrew v2_339 = 30 ∧ verseTotal .Hebrew v2_339 = 1991 := ⟨rfl, rfl⟩

/-- Jeremiah 48:7 (Pym 60, 3448). -/
def v2_340 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Ayin, .NunFinal],
    [.Bet, .Tet, .Het, .KafFinal],
    [.Bet, .Mem, .Ayin, .Shin, .Yod, .KafFinal],
    [.Vav, .Bet, .Alef, .Vav, .Tsadi, .Resh, .Vav, .Tav, .Yod, .KafFinal],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.Tav, .Lamed, .Kaf, .Dalet, .Yod],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Kaf, .Mem, .Yod, .Shin],
    [.Bet, .Gimel, .Vav, .Lamed, .He],
    [.Kaf, .He, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Yod, .Het, .Dalet]
  ]
theorem v2_340_pair : verseCount .Hebrew v2_340 = 60 ∧ verseTotal .Hebrew v2_340 = 3448 := ⟨rfl, rfl⟩

/-- Jeremiah 48:8 (Pym 52, 3435). -/
def v2_341 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Bet, .Alef],
    [.Shin, .Dalet, .Dalet],
    [.Alef, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Yod, .Resh],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Mem, .Lamed, .Tet],
    [.Vav, .Alef, .Bet, .Dalet],
    [.He, .Ayin, .Mem, .Qof],
    [.Vav, .Nun, .Shin, .Mem, .Dalet],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Alef, .Shin, .Resh],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_341_pair : verseCount .Hebrew v2_341 = 52 ∧ verseTotal .Hebrew v2_341 = 3435 := ⟨rfl, rfl⟩

/-- Jeremiah 48:9 (Pym 45, 3009). -/
def v2_342 : VerseOf .Hebrew := [
    [.Tav, .Nun, .Vav],
    [.Tsadi, .Yod, .TsadiFinal],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Nun, .Tsadi, .Alef],
    [.Tav, .Tsadi, .Alef],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Lamed, .Shin, .Mem, .He],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Bet, .He, .NunFinal]
  ]
theorem v2_342_pair : verseCount .Hebrew v2_342 = 45 ∧ verseTotal .Hebrew v2_342 = 3009 := ⟨rfl, rfl⟩

/-- Jeremiah 48:10 (Pym 35, 2427). -/
def v2_343 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Vav, .Resh],
    [.Ayin, .Shin, .He],
    [.Mem, .Lamed, .Alef, .Kaf, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Resh, .Mem, .Yod, .He],
    [.Vav, .Alef, .Resh, .Vav, .Resh],
    [.Mem, .Nun, .Ayin],
    [.Het, .Resh, .Bet, .Vav],
    [.Mem, .Dalet, .MemFinal]
  ]
theorem v2_343_pair : verseCount .Hebrew v2_343 = 35 ∧ verseTotal .Hebrew v2_343 = 2427 := ⟨rfl, rfl⟩

/-- Jeremiah 48:11 (Pym 79, 3491). -/
def v2_344 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Nun, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Nun, .Ayin, .Vav, .Resh, .Yod, .Vav],
    [.Vav, .Shin, .Qof, .Tet],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Shin, .Mem, .Resh, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.He, .Vav, .Resh, .Qof],
    [.Mem, .Kaf, .Lamed, .Yod],
    [.Alef, .Lamed],
    [.Kaf, .Lamed, .Yod],
    [.Vav, .Bet, .Gimel, .Vav, .Lamed, .He],
    [.Lamed, .Alef],
    [.He, .Lamed, .KafFinal],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Mem, .Dalet],
    [.Tet, .Ayin, .Mem, .Vav],
    [.Bet, .Vav],
    [.Vav, .Resh, .Yod, .Het, .Vav],
    [.Lamed, .Alef],
    [.Nun, .Mem, .Resh]
  ]
theorem v2_344_pair : verseCount .Hebrew v2_344 = 79 ∧ verseTotal .Hebrew v2_344 = 3491 := ⟨rfl, rfl⟩

/-- Jeremiah 48:12 (Pym 60, 2384). -/
def v2_345 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Shin, .Lamed, .Het, .Tav, .Yod],
    [.Lamed, .Vav],
    [.Tsadi, .Ayin, .Yod, .MemFinal],
    [.Vav, .Tsadi, .Ayin, .He, .Vav],
    [.Vav, .Kaf, .Lamed, .Yod, .Vav],
    [.Yod, .Resh, .Yod, .Qof, .Vav],
    [.Vav, .Nun, .Bet, .Lamed, .Yod, .He, .MemFinal],
    [.Yod, .Nun, .Pe, .Tsadi, .Vav]
  ]
theorem v2_345_pair : verseCount .Hebrew v2_345 = 60 ∧ verseTotal .Hebrew v2_345 = 2384 := ⟨rfl, rfl⟩

/-- Jeremiah 48:13 (Pym 38, 3127). -/
def v2_346 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Shin],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Kaf, .Mem, .Vav, .Shin],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Bet, .Shin, .Vav],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Mem, .Bet, .Yod, .Tav],
    [.Alef, .Lamed],
    [.Mem, .Bet, .Tet, .Het, .MemFinal]
  ]
theorem v2_346_pair : verseCount .Hebrew v2_346 = 38 ∧ verseTotal .Hebrew v2_346 = 3127 := ⟨rfl, rfl⟩

/-- Jeremiah 48:14 (Pym 33, 1622). -/
def v2_347 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Tav, .Alef, .Mem, .Resh, .Vav],
    [.Gimel, .Bet, .Vav, .Resh, .Yod, .MemFinal],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Alef, .Nun, .Shin, .Yod],
    [.Het, .Yod, .Lamed],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_347_pair : verseCount .Hebrew v2_347 = 33 ∧ verseTotal .Hebrew v2_347 = 1622 := ⟨rfl, rfl⟩

/-- Jeremiah 48:15 (Pym 53, 2567). -/
def v2_348 : VerseOf .Hebrew := [
    [.Shin, .Dalet, .Dalet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Ayin, .Resh, .Yod, .He],
    [.Ayin, .Lamed, .He],
    [.Vav, .Mem, .Bet, .Het, .Resh],
    [.Bet, .Het, .Vav, .Resh, .Yod, .Vav],
    [.Yod, .Resh, .Dalet, .Vav],
    [.Lamed, .Tet, .Bet, .Het],
    [.Nun, .Alef, .MemFinal],
    [.He, .Mem, .Lamed, .KafFinal],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Shin, .Mem, .Vav]
  ]
theorem v2_348_pair : verseCount .Hebrew v2_348 = 53 ∧ verseTotal .Hebrew v2_348 = 2567 := ⟨rfl, rfl⟩

/-- Jeremiah 48:16 (Pym 27, 1388). -/
def v2_349 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Vav, .Bet],
    [.Alef, .Yod, .Dalet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Vav, .Resh, .Ayin, .Tav, .Vav],
    [.Mem, .He, .Resh, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v2_349_pair : verseCount .Hebrew v2_349 = 27 ∧ verseTotal .Hebrew v2_349 = 1388 := ⟨rfl, rfl⟩

/-- Jeremiah 48:17 (Pym 48, 2554). -/
def v2_350 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav],
    [.Vav, .Kaf, .Lamed],
    [.Yod, .Dalet, .Ayin, .Yod],
    [.Shin, .Mem, .Vav],
    [.Alef, .Mem, .Resh, .Vav],
    [.Alef, .Yod, .Kaf, .He],
    [.Nun, .Shin, .Bet, .Resh],
    [.Mem, .Tet, .He],
    [.Ayin, .Zayin],
    [.Mem, .Qof, .Lamed],
    [.Tav, .Pe, .Alef, .Resh, .He]
  ]
theorem v2_350_pair : verseCount .Hebrew v2_350 = 48 ∧ verseTotal .Hebrew v2_350 = 2554 := ⟨rfl, rfl⟩

/-- Jeremiah 48:18 (Pym 50, 3511). -/
def v2_351 : VerseOf .Hebrew := [
    [.Resh, .Dalet, .Yod],
    [.Mem, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .Shin, .Bet, .Yod],
    [.Bet, .Tsadi, .Mem, .Alef],
    [.Yod, .Shin, .Bet, .Tav],
    [.Bet, .Tav],
    [.Dalet, .Yod, .Bet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Ayin, .Lamed, .He],
    [.Bet, .KafFinal],
    [.Shin, .Het, .Tav],
    [.Mem, .Bet, .Tsadi, .Resh, .Yod, .KafFinal]
  ]
theorem v2_351_pair : verseCount .Hebrew v2_351 = 50 ∧ verseTotal .Hebrew v2_351 = 3511 := ⟨rfl, rfl⟩

/-- Jeremiah 48:19 (Pym 46, 3186). -/
def v2_352 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Dalet, .Resh, .KafFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Tsadi, .Pe, .Yod],
    [.Yod, .Vav, .Shin, .Bet, .Tav],
    [.Ayin, .Resh, .Vav, .Ayin, .Resh],
    [.Shin, .Alef, .Lamed, .Yod],
    [.Nun, .Samekh],
    [.Vav, .Nun, .Mem, .Lamed, .Tet, .He],
    [.Alef, .Mem, .Resh, .Yod],
    [.Mem, .He],
    [.Nun, .He, .Yod, .Tav, .He]
  ]
theorem v2_352_pair : verseCount .Hebrew v2_352 = 46 ∧ verseTotal .Hebrew v2_352 = 3186 := ⟨rfl, rfl⟩

/-- Jeremiah 48:20 (Pym 44, 1821). -/
def v2_353 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Shin],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Yod],
    [.Het, .Tav, .He],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Yod],
    [.Vav, .Zayin, .Ayin, .Qof, .Yod],
    [.He, .Gimel, .Yod, .Dalet, .Vav],
    [.Bet, .Alef, .Resh, .Nun, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v2_353_pair : verseCount .Hebrew v2_353 = 44 ∧ verseTotal .Hebrew v2_353 = 1821 := ⟨rfl, rfl⟩

/-- Jeremiah 48:21 (Pym 38, 2289). -/
def v2_354 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Shin, .Pe, .Tet],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Mem, .Yod, .Shin, .Resh],
    [.Alef, .Lamed],
    [.Het, .Lamed, .Vav, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Tsadi, .He],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Vav, .Pe, .Ayin, .Tav]
  ]
theorem v2_354_pair : verseCount .Hebrew v2_354 = 38 ∧ verseTotal .Hebrew v2_354 = 2289 := ⟨rfl, rfl⟩

/-- Jeremiah 48:22 (Pym 26, 1346). -/
def v2_355 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Dalet, .Yod, .Bet, .Vav, .NunFinal],
    [.Vav, .Ayin, .Lamed],
    [.Nun, .Bet, .Vav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Dalet, .Bet, .Lamed, .Tav, .Yod, .MemFinal]
  ]
theorem v2_355_pair : verseCount .Hebrew v2_355 = 26 ∧ verseTotal .Hebrew v2_355 = 1346 := ⟨rfl, rfl⟩

/-- Jeremiah 48:23 (Pym 29, 2147). -/
def v2_356 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Resh, .Yod, .Tav, .Yod, .MemFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Gimel, .Mem, .Vav, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Mem, .Ayin, .Vav, .NunFinal]
  ]
theorem v2_356_pair : verseCount .Hebrew v2_356 = 29 ∧ verseTotal .Hebrew v2_356 = 2147 := ⟨rfl, rfl⟩

/-- Jeremiah 48:24 (Pym 43, 3439). -/
def v2_357 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Lamed],
    [.Qof, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Tsadi, .Resh, .He],
    [.Vav, .Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Ayin, .Resh, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.He, .Resh, .Het, .Qof, .Vav, .Tav],
    [.Vav, .He, .Qof, .Resh, .Bet, .Vav, .Tav]
  ]
theorem v2_357_pair : verseCount .Hebrew v2_357 = 43 ∧ verseTotal .Hebrew v2_357 = 3439 := ⟨rfl, rfl⟩

/-- Jeremiah 48:25 (Pym 29, 1494). -/
def v2_358 : VerseOf .Hebrew := [
    [.Nun, .Gimel, .Dalet, .Ayin, .He],
    [.Qof, .Resh, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Zayin, .Resh, .Ayin, .Vav],
    [.Nun, .Shin, .Bet, .Resh, .He],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_358_pair : verseCount .Hebrew v2_358 = 29 ∧ verseTotal .Hebrew v2_358 = 1494 := ⟨rfl, rfl⟩

/-- Jeremiah 48:26 (Pym 46, 1687). -/
def v2_359 : VerseOf .Hebrew := [
    [.He, .Shin, .Kaf, .Yod, .Resh, .He, .Vav],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Yod, .Lamed],
    [.Vav, .Samekh, .Pe, .Qof],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Qof, .Yod, .Alef, .Vav],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Shin, .Het, .Qof],
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef]
  ]
theorem v2_359_pair : verseCount .Hebrew v2_359 = 46 ∧ verseTotal .Hebrew v2_359 = 1687 := ⟨rfl, rfl⟩

/-- Jeremiah 48:27 (Pym 51, 2634). -/
def v2_360 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Vav, .Alef],
    [.He, .Shin, .Het, .Qof],
    [.He, .Yod, .He],
    [.Lamed, .KafFinal],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Bet, .Gimel, .Nun, .Bet, .Yod, .MemFinal],
    [.Nun, .Mem, .Tsadi, .Alef, .He],
    [.Kaf, .Yod],
    [.Mem, .Dalet, .Yod],
    [.Dalet, .Bet, .Resh, .Yod, .KafFinal],
    [.Bet, .Vav],
    [.Tav, .Tav, .Nun, .Vav, .Dalet, .Dalet]
  ]
theorem v2_360_pair : verseCount .Hebrew v2_360 = 51 ∧ verseTotal .Hebrew v2_360 = 2634 := ⟨rfl, rfl⟩

/-- Jeremiah 48:28 (Pym 48, 2900). -/
def v2_361 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .Vav],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Shin, .Kaf, .Nun, .Vav],
    [.Bet, .Samekh, .Lamed, .Ayin],
    [.Yod, .Shin, .Bet, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .He, .Yod, .Vav],
    [.Kaf, .Yod, .Vav, .Nun, .He],
    [.Tav, .Qof, .Nun, .NunFinal],
    [.Bet, .Ayin, .Bet, .Resh, .Yod],
    [.Pe, .Yod],
    [.Pe, .Het, .Tav]
  ]
theorem v2_361_pair : verseCount .Hebrew v2_361 = 48 ∧ verseTotal .Hebrew v2_361 = 2900 := ⟨rfl, rfl⟩

/-- Jeremiah 48:29 (Pym 41, 1423). -/
def v2_362 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Nun, .Vav],
    [.Gimel, .Alef, .Vav, .NunFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Gimel, .Alef, .He],
    [.Mem, .Alef, .Dalet],
    [.Gimel, .Bet, .He, .Vav],
    [.Vav, .Gimel, .Alef, .Vav, .Nun, .Vav],
    [.Vav, .Gimel, .Alef, .Vav, .Tav, .Vav],
    [.Vav, .Resh, .MemFinal],
    [.Lamed, .Bet, .Vav]
  ]
theorem v2_362_pair : verseCount .Hebrew v2_362 = 41 ∧ verseTotal .Hebrew v2_362 = 1423 := ⟨rfl, rfl⟩

/-- Jeremiah 48:30 (Pym 36, 1956). -/
def v2_363 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Bet, .Resh, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Ayin, .Shin, .Vav]
  ]
theorem v2_363_pair : verseCount .Hebrew v2_363 = 36 ∧ verseTotal .Hebrew v2_363 = 1956 := ⟨rfl, rfl⟩

/-- Jeremiah 48:31 (Pym 44, 1951). -/
def v2_364 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Ayin, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Yod, .Lamed, .Yod, .Lamed],
    [.Vav, .Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Lamed, .He],
    [.Alef, .Zayin, .Ayin, .Qof],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Qof, .Yod, .Resh],
    [.Het, .Resh, .Shin],
    [.Yod, .He, .Gimel, .He]
  ]
theorem v2_364_pair : verseCount .Hebrew v2_364 = 44 ∧ verseTotal .Hebrew v2_364 = 1951 := ⟨rfl, rfl⟩

/-- Jeremiah 48:32 (Pym 67, 3805). -/
def v2_365 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Kaf, .Yod],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Alef, .Bet, .Kaf, .He],
    [.Lamed, .KafFinal],
    [.He, .Gimel, .Pe, .NunFinal],
    [.Shin, .Bet, .Mem, .He],
    [.Nun, .Tet, .Yod, .Shin, .Tav, .Yod, .KafFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Yod, .MemFinal],
    [.Ayin, .Dalet],
    [.Yod, .MemFinal],
    [.Yod, .Ayin, .Zayin, .Resh],
    [.Nun, .Gimel, .Ayin, .Vav],
    [.Ayin, .Lamed],
    [.Qof, .Yod, .Tsadi, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Bet, .Tsadi, .Yod, .Resh, .KafFinal],
    [.Shin, .Dalet, .Dalet],
    [.Nun, .Pe, .Lamed]
  ]
theorem v2_365_pair : verseCount .Hebrew v2_365 = 67 ∧ verseTotal .Hebrew v2_365 = 3805 := ⟨rfl, rfl⟩

/-- Jeremiah 48:33 (Pym 63, 2680). -/
def v2_366 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Alef, .Samekh, .Pe, .He],
    [.Shin, .Mem, .Het, .He],
    [.Vav, .Gimel, .Yod, .Lamed],
    [.Mem, .Kaf, .Resh, .Mem, .Lamed],
    [.Vav, .Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Yod, .Yod, .NunFinal],
    [.Mem, .Yod, .Qof, .Bet, .Yod, .MemFinal],
    [.He, .Shin, .Bet, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Resh, .KafFinal],
    [.He, .Yod, .Dalet, .Dalet],
    [.He, .Yod, .Dalet, .Dalet],
    [.Lamed, .Alef],
    [.He, .Yod, .Dalet, .Dalet]
  ]
theorem v2_366_pair : verseCount .Hebrew v2_366 = 63 ∧ verseTotal .Hebrew v2_366 = 2680 := ⟨rfl, rfl⟩

/-- Jeremiah 48:34 (Pym 71, 5294). -/
def v2_367 : VerseOf .Hebrew := [
    [.Mem, .Zayin, .Ayin, .Qof, .Tav],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Dalet],
    [.Alef, .Lamed, .Ayin, .Lamed, .He],
    [.Ayin, .Dalet],
    [.Yod, .He, .TsadiFinal],
    [.Nun, .Tav, .Nun, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Mem, .Tsadi, .Ayin, .Resh],
    [.Ayin, .Dalet],
    [.Het, .Resh, .Nun, .Yod, .MemFinal],
    [.Ayin, .Gimel, .Lamed, .Tav],
    [.Shin, .Lamed, .Shin, .Yod, .He],
    [.Kaf, .Yod],
    [.Gimel, .MemFinal],
    [.Mem, .Yod],
    [.Nun, .Mem, .Resh, .Yod, .MemFinal],
    [.Lamed, .Mem, .Shin, .Mem, .Vav, .Tav],
    [.Yod, .He, .Yod, .Vav]
  ]
theorem v2_367_pair : verseCount .Hebrew v2_367 = 71 ∧ verseTotal .Hebrew v2_367 = 5294 := ⟨rfl, rfl⟩

/-- Jeremiah 48:35 (Pym 37, 1558). -/
def v2_368 : VerseOf .Hebrew := [
    [.Vav, .He, .Shin, .Bet, .Tav, .Yod],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Ayin, .Lamed, .He],
    [.Bet, .Mem, .He],
    [.Vav, .Mem, .Qof, .Tet, .Yod, .Resh],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .Vav]
  ]
theorem v2_368_pair : verseCount .Hebrew v2_368 = 37 ∧ verseTotal .Hebrew v2_368 = 1558 := ⟨rfl, rfl⟩

/-- Jeremiah 48:36 (Pym 64, 3523). -/
def v2_369 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Bet, .Yod],
    [.Lamed, .Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Het, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Yod, .He, .Mem, .He],
    [.Vav, .Lamed, .Bet, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Nun, .Shin, .Yod],
    [.Qof, .Yod, .Resh],
    [.Het, .Resh, .Shin],
    [.Kaf, .Het, .Lamed, .Yod, .Lamed, .Yod, .MemFinal],
    [.Yod, .He, .Mem, .He],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Yod, .Tav, .Resh, .Tav],
    [.Ayin, .Shin, .He],
    [.Alef, .Bet, .Dalet, .Vav]
  ]
theorem v2_369_pair : verseCount .Hebrew v2_369 = 64 ∧ verseTotal .Hebrew v2_369 = 3523 := ⟨rfl, rfl⟩

/-- Jeremiah 48:37 (Pym 43, 3056). -/
def v2_370 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Shin],
    [.Qof, .Resh, .Het, .He],
    [.Vav, .Kaf, .Lamed],
    [.Zayin, .Qof, .NunFinal],
    [.Gimel, .Resh, .Ayin, .He],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Gimel, .Dalet, .Dalet, .Tav],
    [.Vav, .Ayin, .Lamed],
    [.Mem, .Tav, .Nun, .Yod, .MemFinal],
    [.Shin, .Qof]
  ]
theorem v2_370_pair : verseCount .Hebrew v2_370 = 43 ∧ verseTotal .Hebrew v2_370 = 3056 := ⟨rfl, rfl⟩

/-- Jeremiah 48:38 (Pym 59, 3319). -/
def v2_371 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Gimel, .Gimel, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Bet, .Resh, .Het, .Bet, .Tav, .Yod, .He],
    [.Kaf, .Lamed, .He],
    [.Mem, .Samekh, .Pe, .Dalet],
    [.Kaf, .Yod],
    [.Shin, .Bet, .Resh, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Kaf, .Kaf, .Lamed, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Pe, .TsadiFinal],
    [.Bet, .Vav],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_371_pair : verseCount .Hebrew v2_371 = 59 ∧ verseTotal .Hebrew v2_371 = 3319 := ⟨rfl, rfl⟩

/-- Jeremiah 48:39 (Pym 56, 2585). -/
def v2_372 : VerseOf .Hebrew := [
    [.Alef, .Yod, .KafFinal],
    [.Het, .Tav, .He],
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Vav],
    [.Alef, .Yod, .KafFinal],
    [.He, .Pe, .Nun, .He],
    [.Ayin, .Resh, .PeFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Vav, .Shin],
    [.Vav, .He, .Yod, .He],
    [.Mem, .Vav, .Alef, .Bet],
    [.Lamed, .Shin, .Het, .Qof],
    [.Vav, .Lamed, .Mem, .Het, .Tav, .He],
    [.Lamed, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .Vav]
  ]
theorem v2_372_pair : verseCount .Hebrew v2_372 = 56 ∧ verseTotal .Hebrew v2_372 = 2585 := ⟨rfl, rfl⟩

/-- Jeremiah 48:40 (Pym 37, 1804). -/
def v2_373 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Yod, .Dalet, .Alef, .He],
    [.Vav, .Pe, .Resh, .Shin],
    [.Kaf, .Nun, .Pe, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v2_373_pair : verseCount .Hebrew v2_373 = 37 ∧ verseTotal .Hebrew v2_373 = 1804 := ⟨rfl, rfl⟩

/-- Jeremiah 48:41 (Pym 56, 3312). -/
def v2_374 : VerseOf .Hebrew := [
    [.Nun, .Lamed, .Kaf, .Dalet, .He],
    [.He, .Qof, .Resh, .Yod, .Vav, .Tav],
    [.Vav, .He, .Mem, .Tsadi, .Dalet, .Vav, .Tav],
    [.Nun, .Tav, .Pe, .Shin, .He],
    [.Vav, .He, .Yod, .He],
    [.Lamed, .Bet],
    [.Gimel, .Bet, .Vav, .Resh, .Yod],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Kaf, .Lamed, .Bet],
    [.Alef, .Shin, .He],
    [.Mem, .Tsadi, .Resh, .He]
  ]
theorem v2_374_pair : verseCount .Hebrew v2_374 = 56 ∧ verseTotal .Hebrew v2_374 = 3312 := ⟨rfl, rfl⟩

/-- Jeremiah 48:42 (Pym 25, 807). -/
def v2_375 : VerseOf .Hebrew := [
    [.Vav, .Nun, .Shin, .Mem, .Dalet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Mem, .Ayin, .MemFinal],
    [.Kaf, .Yod],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.He, .Gimel, .Dalet, .Yod, .Lamed]
  ]
theorem v2_375_pair : verseCount .Hebrew v2_375 = 25 ∧ verseTotal .Hebrew v2_375 = 807 := ⟨rfl, rfl⟩

/-- Jeremiah 48:43 (Pym 29, 1294). -/
def v2_376 : VerseOf .Hebrew := [
    [.Pe, .Het, .Dalet],
    [.Vav, .Pe, .Het, .Tav],
    [.Vav, .Pe, .Het],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Yod, .Vav, .Shin, .Bet],
    [.Mem, .Vav, .Alef, .Bet],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_376_pair : verseCount .Hebrew v2_376 = 29 ∧ verseTotal .Hebrew v2_376 = 1294 := ⟨rfl, rfl⟩

/-- Jeremiah 48:44 (Pym 70, 3560). -/
def v2_377 : VerseOf .Hebrew := [
    [.He, .Nun, .Yod, .Samekh],
    [.Mem, .Pe, .Nun, .Yod],
    [.He, .Pe, .Het, .Dalet],
    [.Yod, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.He, .Pe, .Het, .Tav],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Pe, .Het, .Tav],
    [.Yod, .Lamed, .Kaf, .Dalet],
    [.Bet, .Pe, .Het],
    [.Kaf, .Yod],
    [.Alef, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Lamed],
    [.Mem, .Vav, .Alef, .Bet],
    [.Shin, .Nun, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_377_pair : verseCount .Hebrew v2_377 = 70 ∧ verseTotal .Hebrew v2_377 = 3560 := ⟨rfl, rfl⟩

/-- Jeremiah 48:45 (Pym 70, 3578). -/
def v2_378 : VerseOf .Hebrew := [
    [.Bet, .Tsadi, .Lamed],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Ayin, .Mem, .Dalet, .Vav],
    [.Mem, .Kaf, .Het],
    [.Nun, .Samekh, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Shin],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Vav, .Lamed, .He, .Bet, .He],
    [.Mem, .Bet, .Yod, .NunFinal],
    [.Samekh, .Yod, .Het, .Vav, .NunFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed],
    [.Pe, .Alef, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Vav, .Qof, .Dalet, .Qof, .Dalet],
    [.Bet, .Nun, .Yod],
    [.Shin, .Alef, .Vav, .NunFinal]
  ]
theorem v2_378_pair : verseCount .Hebrew v2_378 = 70 ∧ verseTotal .Hebrew v2_378 = 3578 := ⟨rfl, rfl⟩

/-- Jeremiah 48:46 (Pym 43, 1976). -/
def v2_379 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Yod],
    [.Lamed, .KafFinal],
    [.Mem, .Vav, .Alef, .Bet],
    [.Alef, .Bet, .Dalet],
    [.Ayin, .MemFinal],
    [.Kaf, .Mem, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Lamed, .Qof, .Het, .Vav],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Bet, .Shin, .Bet, .Yod],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .KafFinal],
    [.Bet, .Shin, .Bet, .Yod, .He]
  ]
theorem v2_379_pair : verseCount .Hebrew v2_379 = 43 ∧ verseTotal .Hebrew v2_379 = 1976 := ⟨rfl, rfl⟩

/-- Jeremiah 48:47 (Pym 44, 2930). -/
def v2_380 : VerseOf .Hebrew := [
    [.Vav, .Shin, .Bet, .Tav, .Yod],
    [.Shin, .Bet, .Vav, .Tav],
    [.Mem, .Vav, .Alef, .Bet],
    [.Bet, .Alef, .Het, .Resh, .Yod, .Tav],
    [.He, .Yod, .Mem, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Dalet],
    [.He, .Nun, .He],
    [.Mem, .Shin, .Pe, .Tet],
    [.Mem, .Vav, .Alef, .Bet]
  ]
theorem v2_380_pair : verseCount .Hebrew v2_380 = 44 ∧ verseTotal .Hebrew v2_380 = 2930 := ⟨rfl, rfl⟩

/-- Jeremiah 49:1 (Pym 69, 3833). -/
def v2_381 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .MemFinal],
    [.Yod, .Vav, .Resh, .Shin],
    [.Alef, .Yod, .NunFinal],
    [.Lamed, .Vav],
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Yod, .Resh, .Shin],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Alef, .Tav],
    [.Gimel, .Dalet],
    [.Vav, .Ayin, .Mem, .Vav],
    [.Bet, .Ayin, .Resh, .Yod, .Vav],
    [.Yod, .Shin, .Bet]
  ]
theorem v2_381_pair : verseCount .Hebrew v2_381 = 69 ∧ verseTotal .Hebrew v2_381 = 3833 := ⟨rfl, rfl⟩

/-- Jeremiah 49:2 (Pym 99, 8564). -/
def v2_382 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .NunFinal],
    [.He, .Nun, .He],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Bet, .Alef, .Yod, .MemFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Vav, .He, .Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed],
    [.Resh, .Bet, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Tav, .Resh, .Vav, .Ayin, .Tav],
    [.Mem, .Lamed, .Het, .Mem, .He],
    [.Vav, .He, .Yod, .Tav, .He],
    [.Lamed, .Tav, .Lamed],
    [.Shin, .Mem, .Mem, .He],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .He],
    [.Bet, .Alef, .Shin],
    [.Tav, .Tsadi, .Tav, .Nun, .He],
    [.Vav, .Yod, .Resh, .Shin],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Resh, .Shin, .Yod, .Vav],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_382_pair : verseCount .Hebrew v2_382 = 99 ∧ verseTotal .Hebrew v2_382 = 8564 := ⟨rfl, rfl⟩

/-- Jeremiah 49:3 (Pym 89, 5101). -/
def v2_383 : VerseOf .Hebrew := [
    [.He, .Yod, .Lamed, .Yod, .Lamed, .Yod],
    [.Het, .Shin, .Bet, .Vav, .NunFinal],
    [.Kaf, .Yod],
    [.Shin, .Dalet, .Dalet, .He],
    [.Ayin, .Yod],
    [.Tsadi, .Ayin, .Qof, .Nun, .He],
    [.Bet, .Nun, .Vav, .Tav],
    [.Resh, .Bet, .He],
    [.Het, .Gimel, .Resh, .Nun, .He],
    [.Shin, .Qof, .Yod, .MemFinal],
    [.Samekh, .Pe, .Dalet, .Nun, .He],
    [.Vav, .He, .Tav, .Shin, .Vav, .Tet, .Tet, .Nun, .He],
    [.Bet, .Gimel, .Dalet, .Resh, .Vav, .Tav],
    [.Kaf, .Yod],
    [.Mem, .Lamed, .Kaf, .MemFinal],
    [.Bet, .Gimel, .Vav, .Lamed, .He],
    [.Yod, .Lamed, .KafFinal],
    [.Kaf, .He, .Nun, .Yod, .Vav],
    [.Vav, .Shin, .Resh, .Yod, .Vav],
    [.Yod, .Het, .Dalet, .Yod, .Vav]
  ]
theorem v2_383_pair : verseCount .Hebrew v2_383 = 89 ∧ verseTotal .Hebrew v2_383 = 5101 := ⟨rfl, rfl⟩

/-- Jeremiah 49:4 (Pym 50, 2995). -/
def v2_384 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Tav, .Tav, .He, .Lamed, .Lamed, .Yod],
    [.Bet, .Ayin, .Mem, .Qof, .Yod, .MemFinal],
    [.Zayin, .Bet],
    [.Ayin, .Mem, .Qof, .KafFinal],
    [.He, .Bet, .Tav],
    [.He, .Shin, .Vav, .Bet, .Bet, .He],
    [.He, .Bet, .Tet, .Het, .He],
    [.Bet, .Alef, .Tsadi, .Resh, .Tav, .Yod, .He],
    [.Mem, .Yod],
    [.Yod, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod]
  ]
theorem v2_384_pair : verseCount .Hebrew v2_384 = 50 ∧ verseTotal .Hebrew v2_384 = 2995 := ⟨rfl, rfl⟩

/-- Jeremiah 49:5 (Pym 66, 2647). -/
def v2_385 : VerseOf .Hebrew := [
    [.He, .Nun, .Nun, .Yod],
    [.Mem, .Bet, .Yod, .Alef],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Pe, .Het, .Dalet],
    [.Nun, .Alef, .MemFinal],
    [.Alef, .Dalet, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.Mem, .Kaf, .Lamed],
    [.Samekh, .Bet, .Yod, .Bet, .Yod, .KafFinal],
    [.Vav, .Nun, .Dalet, .Het, .Tav, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Qof, .Bet, .TsadiFinal],
    [.Lamed, .Nun, .Dalet, .Dalet]
  ]
theorem v2_385_pair : verseCount .Hebrew v2_385 = 66 ∧ verseTotal .Hebrew v2_385 = 2647 := ⟨rfl, rfl⟩

/-- Jeremiah 49:6 (Pym 31, 2062). -/
def v2_386 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Alef, .Shin, .Yod, .Bet],
    [.Alef, .Tav],
    [.Shin, .Bet, .Vav, .Tav],
    [.Bet, .Nun, .Yod],
    [.Ayin, .Mem, .Vav, .NunFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_386_pair : verseCount .Hebrew v2_386 = 31 ∧ verseTotal .Hebrew v2_386 = 2062 := ⟨rfl, rfl⟩

/-- Jeremiah 49:7 (Pym 57, 2743). -/
def v2_387 : VerseOf .Hebrew := [
    [.Lamed, .Alef, .Dalet, .Vav, .MemFinal],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Tsadi, .Bet, .Alef, .Vav, .Tav],
    [.He, .Alef, .Yod, .NunFinal],
    [.Ayin, .Vav, .Dalet],
    [.Het, .Kaf, .Mem, .He],
    [.Bet, .Tav, .Yod, .Mem, .NunFinal],
    [.Alef, .Bet, .Dalet, .He],
    [.Ayin, .Tsadi, .He],
    [.Mem, .Bet, .Nun, .Yod, .MemFinal],
    [.Nun, .Samekh, .Resh, .Het, .He],
    [.Het, .Kaf, .Mem, .Tav, .MemFinal]
  ]
theorem v2_387_pair : verseCount .Hebrew v2_387 = 57 ∧ verseTotal .Hebrew v2_387 = 2743 := ⟨rfl, rfl⟩

/-- Jeremiah 49:8 (Pym 49, 3625). -/
def v2_388 : VerseOf .Hebrew := [
    [.Nun, .Samekh, .Vav],
    [.He, .Pe, .Nun, .Vav],
    [.He, .Ayin, .Mem, .Yod, .Qof, .Vav],
    [.Lamed, .Shin, .Bet, .Tav],
    [.Yod, .Shin, .Bet, .Yod],
    [.Dalet, .Dalet, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Dalet],
    [.Ayin, .Shin, .Vav],
    [.He, .Bet, .Alef, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Tav],
    [.Pe, .Qof, .Dalet, .Tav, .Yod, .Vav]
  ]
theorem v2_388_pair : verseCount .Hebrew v2_388 = 49 ∧ verseTotal .Hebrew v2_388 = 3625 := ⟨rfl, rfl⟩

/-- Jeremiah 49:9 (Pym 46, 2538). -/
def v2_389 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Yod, .MemFinal],
    [.Bet, .Alef, .Vav],
    [.Lamed, .KafFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Alef, .Resh, .Vav],
    [.Ayin, .Vav, .Lamed, .Lamed, .Vav, .Tav],
    [.Alef, .MemFinal],
    [.Gimel, .Nun, .Bet, .Yod, .MemFinal],
    [.Bet, .Lamed, .Yod, .Lamed, .He],
    [.He, .Shin, .Het, .Yod, .Tav, .Vav],
    [.Dalet, .Yod, .MemFinal]
  ]
theorem v2_389_pair : verseCount .Hebrew v2_389 = 46 ∧ verseTotal .Hebrew v2_389 = 2538 := ⟨rfl, rfl⟩

/-- Jeremiah 49:10 (Pym 63, 4541). -/
def v2_390 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Het, .Shin, .Pe, .Tav, .Yod],
    [.Alef, .Tav],
    [.Ayin, .Shin, .Vav],
    [.Gimel, .Lamed, .Yod, .Tav, .Yod],
    [.Alef, .Tav],
    [.Mem, .Samekh, .Tav, .Resh, .Yod, .Vav],
    [.Vav, .Nun, .Het, .Bet, .He],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Kaf, .Lamed],
    [.Shin, .Dalet, .Dalet],
    [.Zayin, .Resh, .Ayin, .Vav],
    [.Vav, .Alef, .Het, .Yod, .Vav],
    [.Vav, .Shin, .Kaf, .Nun, .Yod, .Vav],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v2_390_pair : verseCount .Hebrew v2_390 = 63 ∧ verseTotal .Hebrew v2_390 = 4541 := ⟨rfl, rfl⟩

/-- Jeremiah 49:11 (Pym 32, 1741). -/
def v2_391 : VerseOf .Hebrew := [
    [.Ayin, .Zayin, .Bet, .He],
    [.Yod, .Tav, .Mem, .Yod, .KafFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Het, .Yod, .He],
    [.Vav, .Alef, .Lamed, .Mem, .Nun, .Tav, .Yod, .KafFinal],
    [.Ayin, .Lamed, .Yod],
    [.Tav, .Bet, .Tet, .Het, .Vav]
  ]
theorem v2_391_pair : verseCount .Hebrew v2_391 = 32 ∧ verseTotal .Hebrew v2_391 = 1741 := ⟨rfl, rfl⟩

/-- Jeremiah 49:12 (Pym 70, 7622). -/
def v2_392 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.He, .Nun, .He],
    [.Alef, .Shin, .Resh],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Shin, .Pe, .Tet, .MemFinal],
    [.Lamed, .Shin, .Tav, .Vav, .Tav],
    [.He, .Kaf, .Vav, .Samekh],
    [.Shin, .Tav, .Vav],
    [.Yod, .Shin, .Tav, .Vav],
    [.Vav, .Alef, .Tav, .He],
    [.He, .Vav, .Alef],
    [.Nun, .Qof, .He],
    [.Tav, .Nun, .Qof, .He],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Qof, .He],
    [.Kaf, .Yod],
    [.Shin, .Tav, .He],
    [.Tav, .Shin, .Tav, .He]
  ]
theorem v2_392_pair : verseCount .Hebrew v2_392 = 70 ∧ verseTotal .Hebrew v2_392 = 7622 := ⟨rfl, rfl⟩

/-- Jeremiah 49:13 (Pym 69, 4490). -/
def v2_393 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Bet, .Yod],
    [.Nun, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Kaf, .Yod],
    [.Lamed, .Shin, .Mem, .He],
    [.Lamed, .Het, .Resh, .Pe, .He],
    [.Lamed, .Het, .Resh, .Bet],
    [.Vav, .Lamed, .Qof, .Lamed, .Lamed, .He],
    [.Tav, .He, .Yod, .He],
    [.Bet, .Tsadi, .Resh, .He],
    [.Vav, .Kaf, .Lamed],
    [.Ayin, .Resh, .Yod, .He],
    [.Tav, .He, .Yod, .Yod, .Nun, .He],
    [.Lamed, .Het, .Resh, .Bet, .Vav, .Tav],
    [.Ayin, .Vav, .Lamed, .MemFinal]
  ]
theorem v2_393_pair : verseCount .Hebrew v2_393 = 69 ∧ verseTotal .Hebrew v2_393 = 4490 := ⟨rfl, rfl⟩

/-- Jeremiah 49:14 (Pym 55, 3463). -/
def v2_394 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Vav, .Ayin, .He],
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Mem, .Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Tsadi, .Yod, .Resh],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Shin, .Lamed, .Vav, .Het],
    [.He, .Tav, .Qof, .Bet, .Tsadi, .Vav],
    [.Vav, .Bet, .Alef, .Vav],
    [.Ayin, .Lamed, .Yod, .He],
    [.Vav, .Qof, .Vav, .Mem, .Vav],
    [.Lamed, .Mem, .Lamed, .Het, .Mem, .He]
  ]
theorem v2_394_pair : verseCount .Hebrew v2_394 = 55 ∧ verseTotal .Hebrew v2_394 = 3463 := ⟨rfl, rfl⟩

/-- Jeremiah 49:15 (Pym 26, 1262). -/
def v2_395 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Nun, .He],
    [.Qof, .Tet, .NunFinal],
    [.Nun, .Tav, .Tav, .Yod, .KafFinal],
    [.Bet, .Gimel, .Vav, .Yod, .MemFinal],
    [.Bet, .Zayin, .Vav, .Yod],
    [.Bet, .Alef, .Dalet, .MemFinal]
  ]
theorem v2_395_pair : verseCount .Hebrew v2_395 = 26 ∧ verseTotal .Hebrew v2_395 = 1262 := ⟨rfl, rfl⟩

/-- Jeremiah 49:16 (Pym 75, 5534). -/
def v2_396 : VerseOf .Hebrew := [
    [.Tav, .Pe, .Lamed, .Tsadi, .Tav, .KafFinal],
    [.He, .Shin, .Yod, .Alef],
    [.Alef, .Tav, .KafFinal],
    [.Zayin, .Dalet, .Vav, .NunFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Bet, .Het, .Gimel, .Vav, .Yod],
    [.He, .Samekh, .Lamed, .Ayin],
    [.Tav, .Pe, .Shin, .Yod],
    [.Mem, .Resh, .Vav, .MemFinal],
    [.Gimel, .Bet, .Ayin, .He],
    [.Kaf, .Yod],
    [.Tav, .Gimel, .Bet, .Yod, .He],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Qof, .Nun, .KafFinal],
    [.Mem, .Shin, .MemFinal],
    [.Alef, .Vav, .Resh, .Yod, .Dalet, .KafFinal],
    [.Nun, .Alef, .MemFinal],
    [.Yod, .He, .Vav, .He]
  ]
theorem v2_396_pair : verseCount .Hebrew v2_396 = 75 ∧ verseTotal .Hebrew v2_396 = 5534 := ⟨rfl, rfl⟩

/-- Jeremiah 49:17 (Pym 39, 2876). -/
def v2_397 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .Tav, .He],
    [.Alef, .Dalet, .Vav, .MemFinal],
    [.Lamed, .Shin, .Mem, .He],
    [.Kaf, .Lamed],
    [.Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod, .He],
    [.Yod, .Shin, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh, .Qof],
    [.Ayin, .Lamed],
    [.Kaf, .Lamed],
    [.Mem, .Kaf, .Vav, .Tav, .He]
  ]
theorem v2_397_pair : verseCount .Hebrew v2_397 = 39 ∧ verseTotal .Hebrew v2_397 = 2876 := ⟨rfl, rfl⟩

/-- Jeremiah 49:18 (Pym 51, 3002). -/
def v2_398 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He, .Pe, .Kaf, .Tav],
    [.Samekh, .Dalet, .MemFinal],
    [.Vav, .Ayin, .Mem, .Resh, .He],
    [.Vav, .Shin, .Kaf, .Nun, .Yod, .He],
    [.Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet],
    [.Shin, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Gimel, .Vav, .Resh],
    [.Bet, .He],
    [.Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal]
  ]
theorem v2_398_pair : verseCount .Hebrew v2_398 = 51 ∧ verseTotal .Hebrew v2_398 = 3002 := ⟨rfl, rfl⟩

/-- Jeremiah 49:19 (Pym 102, 4221). -/
def v2_399 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Kaf, .Alef, .Resh, .Yod, .He],
    [.Yod, .Ayin, .Lamed, .He],
    [.Mem, .Gimel, .Alef, .Vav, .NunFinal],
    [.He, .Yod, .Resh, .Dalet, .NunFinal],
    [.Alef, .Lamed],
    [.Nun, .Vav, .He],
    [.Alef, .Yod, .Tav, .NunFinal],
    [.Kaf, .Yod],
    [.Alef, .Resh, .Gimel, .Yod, .Ayin, .He],
    [.Alef, .Resh, .Yod, .Tsadi, .Nun, .Vav],
    [.Mem, .Ayin, .Lamed, .Yod, .He],
    [.Vav, .Mem, .Yod],
    [.Bet, .Het, .Vav, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Alef, .Pe, .Qof, .Dalet],
    [.Kaf, .Yod],
    [.Mem, .Yod],
    [.Kaf, .Mem, .Vav, .Nun, .Yod],
    [.Vav, .Mem, .Yod],
    [.Yod, .Ayin, .Yod, .Dalet, .Nun, .Yod],
    [.Vav, .Mem, .Yod],
    [.Zayin, .He],
    [.Resh, .Ayin, .He],
    [.Alef, .Shin, .Resh],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod]
  ]
theorem v2_399_pair : verseCount .Hebrew v2_399 = 102 ∧ verseTotal .Hebrew v2_399 = 4221 := ⟨rfl, rfl⟩
