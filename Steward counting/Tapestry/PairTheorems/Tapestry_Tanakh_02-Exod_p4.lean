/-!
# The Tapestry — Tanakh 02-Exod, part 4 of 4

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


/-- Exodus 40:26 (Pym 31, 1866). -/
def v3_0 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Zayin, .He, .Bet],
    [.Bet, .Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Lamed, .Pe, .Nun, .Yod],
    [.He, .Pe, .Resh, .Kaf, .Tav]
  ]
theorem v3_0_pair : verseCount .Hebrew v3_0 = 31 ∧ verseTotal .Hebrew v3_0 = 1866 := ⟨rfl, rfl⟩

/-- Exodus 40:27 (Pym 33, 2694). -/
def v3_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Tet, .Resh],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Qof, .Tet, .Resh, .Tav],
    [.Samekh, .Mem, .Yod, .MemFinal],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v3_1_pair : verseCount .Hebrew v3_1 = 33 ∧ verseTotal .Hebrew v3_1 = 2694 := ⟨rfl, rfl⟩

/-- Exodus 40:28 (Pym 18, 1810). -/
def v3_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.He, .Pe, .Tav, .Het],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v3_2_pair : verseCount .Hebrew v3_2 = 18 ∧ verseTotal .Hebrew v3_2 = 1810 := ⟨rfl, rfl⟩

/-- Exodus 40:29 (Pym 65, 4620). -/
def v3_3 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Tav],
    [.Mem, .Zayin, .Bet, .Het],
    [.He, .Ayin, .Lamed, .He],
    [.Shin, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Mem, .Shin, .Kaf, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Yod, .Ayin, .Lamed],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Alef, .Tav],
    [.He, .Ayin, .Lamed, .He],
    [.Vav, .Alef, .Tav],
    [.He, .Mem, .Nun, .Het, .He],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v3_3_pair : verseCount .Hebrew v3_3 = 65 ∧ verseTotal .Hebrew v3_3 = 4620 := ⟨rfl, rfl⟩

/-- Exodus 40:30 (Pym 44, 2574). -/
def v3_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .MemFinal],
    [.Alef, .Tav],
    [.He, .Kaf, .Yod, .Resh],
    [.Bet, .Yod, .NunFinal],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Bet, .Yod, .NunFinal],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Shin, .Mem, .He],
    [.Mem, .Yod, .MemFinal],
    [.Lamed, .Resh, .Het, .Tsadi, .He]
  ]
theorem v3_4_pair : verseCount .Hebrew v3_4 = 44 ∧ verseTotal .Hebrew v3_4 = 2574 := ⟨rfl, rfl⟩

/-- Exodus 40:31 (Pym 38, 2292). -/
def v3_5 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Het, .Tsadi, .Vav],
    [.Mem, .Mem, .Nun, .Vav],
    [.Mem, .Shin, .He],
    [.Vav, .Alef, .He, .Resh, .NunFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Alef, .Tav],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Resh, .Gimel, .Lamed, .Yod, .He, .MemFinal]
  ]
theorem v3_5_pair : verseCount .Hebrew v3_5 = 38 ∧ verseTotal .Hebrew v3_5 = 2292 := ⟨rfl, rfl⟩

/-- Exodus 40:32 (Pym 48, 2783). -/
def v3_6 : VerseOf .Hebrew := [
    [.Bet, .Bet, .Alef, .MemFinal],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Bet, .Qof, .Resh, .Bet, .Tav, .MemFinal],
    [.Alef, .Lamed],
    [.He, .Mem, .Zayin, .Bet, .Het],
    [.Yod, .Resh, .Het, .Tsadi, .Vav],
    [.Kaf, .Alef, .Shin, .Resh],
    [.Tsadi, .Vav, .He],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Tav],
    [.Mem, .Shin, .He]
  ]
theorem v3_6_pair : verseCount .Hebrew v3_6 = 48 ∧ verseTotal .Hebrew v3_6 = 2783 := ⟨rfl, rfl⟩

/-- Exodus 40:33 (Pym 56, 4240). -/
def v3_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Tav],
    [.He, .Het, .Tsadi, .Resh],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Lamed, .Mem, .Shin, .Kaf, .NunFinal],
    [.Vav, .Lamed, .Mem, .Zayin, .Bet, .Het],
    [.Vav, .Yod, .Tav, .NunFinal],
    [.Alef, .Tav],
    [.Mem, .Samekh, .KafFinal],
    [.Shin, .Ayin, .Resh],
    [.He, .Het, .Tsadi, .Resh],
    [.Vav, .Yod, .Kaf, .Lamed],
    [.Mem, .Shin, .He],
    [.Alef, .Tav],
    [.He, .Mem, .Lamed, .Alef, .Kaf, .He]
  ]
theorem v3_7_pair : verseCount .Hebrew v3_7 = 56 ∧ verseTotal .Hebrew v3_7 = 4240 := ⟨rfl, rfl⟩

/-- Exodus 40:34 (Pym 36, 1779). -/
def v3_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Kaf, .Samekh],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Alef, .Tav],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v3_8_pair : verseCount .Hebrew v3_8 = 36 ∧ verseTotal .Hebrew v3_8 = 1779 := ⟨rfl, rfl⟩

/-- Exodus 40:35 (Pym 54, 2310). -/
def v3_9 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Lamed],
    [.Mem, .Shin, .He],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Alef, .Lamed],
    [.Alef, .He, .Lamed],
    [.Mem, .Vav, .Ayin, .Dalet],
    [.Kaf, .Yod],
    [.Shin, .Kaf, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Kaf, .Bet, .Vav, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Lamed, .Alef],
    [.Alef, .Tav],
    [.He, .Mem, .Shin, .Kaf, .NunFinal]
  ]
theorem v3_9_pair : verseCount .Hebrew v3_9 = 54 ∧ verseTotal .Hebrew v3_9 = 2310 := ⟨rfl, rfl⟩

/-- Exodus 40:36 (Pym 40, 2275). -/
def v3_10 : VerseOf .Hebrew := [
    [.Vav, .Bet, .He, .Ayin, .Lamed, .Vav, .Tav],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Mem, .Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Bet, .Nun, .Yod],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal]
  ]
theorem v3_10_pair : verseCount .Hebrew v3_10 = 40 ∧ verseTotal .Hebrew v3_10 = 2275 := ⟨rfl, rfl⟩

/-- Exodus 40:37 (Pym 30, 1192). -/
def v3_11 : VerseOf .Hebrew := [
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He],
    [.He, .Ayin, .Nun, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Samekh, .Ayin, .Vav],
    [.Ayin, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Lamed, .Tav, .Vav]
  ]
theorem v3_11_pair : verseCount .Hebrew v3_11 = 30 ∧ verseTotal .Hebrew v3_11 = 1192 := ⟨rfl, rfl⟩

/-- Exodus 40:38 (Pym 57, 3097). -/
def v3_12 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Nun, .NunFinal],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Lamed],
    [.He, .Mem, .Shin, .Kaf, .NunFinal],
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Vav, .Alef, .Shin],
    [.Tav, .He, .Yod, .He],
    [.Lamed, .Yod, .Lamed, .He],
    [.Bet, .Vav],
    [.Lamed, .Ayin, .Yod, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Bet, .Yod, .Tav],
    [.Yod, .Shin, .Resh, .Alef, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Mem, .Samekh, .Ayin, .Yod, .He, .MemFinal]
  ]
theorem v3_12_pair : verseCount .Hebrew v3_12 = 57 ∧ verseTotal .Hebrew v3_12 = 3097 := ⟨rfl, rfl⟩
