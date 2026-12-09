/-!
# The Tapestry — Tanakh 29-Job, part 1 of 3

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


/-- Job 1:1 (Pym 53, 3349). -/
def v0_0 : VerseOf .Hebrew := [
    [.Alef, .Yod, .Shin],
    [.He, .Yod, .He],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Ayin, .Vav, .TsadiFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Shin, .Mem, .Vav],
    [.Vav, .He, .Yod, .He],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Ayin]
  ]
theorem v0_0_pair : verseCount .Hebrew v0_0 = 53 ∧ verseTotal .Hebrew v0_0 = 3349 := ⟨rfl, rfl⟩

/-- Job 1:2 (Pym 25, 1677). -/
def v0_1 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Lamed, .Dalet, .Vav],
    [.Lamed, .Vav],
    [.Shin, .Bet, .Ayin, .He],
    [.Bet, .Nun, .Yod, .MemFinal],
    [.Vav, .Shin, .Lamed, .Vav, .Shin],
    [.Bet, .Nun, .Vav, .Tav]
  ]
theorem v0_1_pair : verseCount .Hebrew v0_1 = 25 ∧ verseTotal .Hebrew v0_1 = 1677 := ⟨rfl, rfl⟩

/-- Job 1:3 (Pym 98, 6489). -/
def v0_2 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Mem, .Qof, .Nun, .He, .Vav],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Tsadi, .Alef, .NunFinal],
    [.Vav, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Lamed, .Pe, .Yod],
    [.Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Tsadi, .Mem, .Dalet],
    [.Bet, .Qof, .Resh],
    [.Vav, .Het, .Mem, .Shin],
    [.Mem, .Alef, .Vav, .Tav],
    [.Alef, .Tav, .Vav, .Nun, .Vav, .Tav],
    [.Vav, .Ayin, .Bet, .Dalet, .He],
    [.Resh, .Bet, .He],
    [.Mem, .Alef, .Dalet],
    [.Vav, .Yod, .He, .Yod],
    [.He, .Alef, .Yod, .Shin],
    [.He, .He, .Vav, .Alef],
    [.Gimel, .Dalet, .Vav, .Lamed],
    [.Mem, .Kaf, .Lamed],
    [.Bet, .Nun, .Yod],
    [.Qof, .Dalet, .MemFinal]
  ]
theorem v0_2_pair : verseCount .Hebrew v0_2 = 98 ∧ verseTotal .Hebrew v0_2 = 6489 := ⟨rfl, rfl⟩

/-- Job 1:4 (Pym 63, 5622). -/
def v0_3 : VerseOf .Hebrew := [
    [.Vav, .He, .Lamed, .Kaf, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Ayin, .Shin, .Vav],
    [.Mem, .Shin, .Tav, .He],
    [.Bet, .Yod, .Tav],
    [.Alef, .Yod, .Shin],
    [.Yod, .Vav, .Mem, .Vav],
    [.Vav, .Shin, .Lamed, .Het, .Vav],
    [.Vav, .Qof, .Resh, .Alef, .Vav],
    [.Lamed, .Shin, .Lamed, .Shin, .Tav],
    [.Alef, .Het, .Yod, .Tav, .Yod, .He, .MemFinal],
    [.Lamed, .Alef, .Kaf, .Lamed],
    [.Vav, .Lamed, .Shin, .Tav, .Vav, .Tav],
    [.Ayin, .Mem, .He, .MemFinal]
  ]
theorem v0_3_pair : verseCount .Hebrew v0_3 = 63 ∧ verseTotal .Hebrew v0_3 = 5622 := ⟨rfl, rfl⟩

/-- Job 1:5 (Pym 113, 5105). -/
def v0_4 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.Kaf, .Yod],
    [.He, .Qof, .Yod, .Pe, .Vav],
    [.Yod, .Mem, .Yod],
    [.He, .Mem, .Shin, .Tav, .He],
    [.Vav, .Yod, .Shin, .Lamed, .Het],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Qof, .Dalet, .Shin, .MemFinal],
    [.Vav, .He, .Shin, .Kaf, .Yod, .MemFinal],
    [.Bet, .Bet, .Qof, .Resh],
    [.Vav, .He, .Ayin, .Lamed, .He],
    [.Ayin, .Lamed, .Vav, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Kaf, .Lamed, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Vav, .Lamed, .Yod],
    [.Het, .Tet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.Vav, .Bet, .Resh, .Kaf, .Vav],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Bet, .Lamed, .Bet, .Bet, .MemFinal],
    [.Kaf, .Kaf, .He],
    [.Yod, .Ayin, .Shin, .He],
    [.Alef, .Yod, .Vav, .Bet],
    [.Kaf, .Lamed],
    [.He, .Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_4_pair : verseCount .Hebrew v0_4 = 113 ∧ verseTotal .Hebrew v0_4 = 5105 := ⟨rfl, rfl⟩

/-- Job 1:6 (Pym 50, 1833). -/
def v0_5 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_5_pair : verseCount .Hebrew v0_5 = 50 ∧ verseTotal .Hebrew v0_5 = 1833 := ⟨rfl, rfl⟩

/-- Job 1:7 (Pym 58, 3527). -/
def v0_6 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.Mem, .Alef, .Yod, .NunFinal],
    [.Tav, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Vav, .Tet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .He]
  ]
theorem v0_6_pair : verseCount .Hebrew v0_6 = 58 ∧ verseTotal .Hebrew v0_6 = 3527 := ⟨rfl, rfl⟩

/-- Job 1:8 (Pym 68, 4275). -/
def v0_7 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.He, .Shin, .Mem, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Ayin, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Ayin]
  ]
theorem v0_7_pair : verseCount .Hebrew v0_7 = 68 ∧ verseTotal .Hebrew v0_7 = 4275 := ⟨rfl, rfl⟩

/-- Job 1:9 (Pym 35, 1603). -/
def v0_8 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Het, .Nun, .MemFinal],
    [.Yod, .Resh, .Alef],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_8_pair : verseCount .Hebrew v0_8 = 35 ∧ verseTotal .Hebrew v0_8 = 1603 := ⟨rfl, rfl⟩

/-- Job 1:10 (Pym 61, 4459). -/
def v0_9 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Tav],
    [.Shin, .Kaf, .Tav],
    [.Bet, .Ayin, .Dalet, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Mem, .Samekh, .Bet, .Yod, .Bet],
    [.Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .Vav],
    [.Bet, .Resh, .Kaf, .Tav],
    [.Vav, .Mem, .Qof, .Nun, .He, .Vav],
    [.Pe, .Resh, .TsadiFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_9_pair : verseCount .Hebrew v0_9 = 61 ∧ verseTotal .Hebrew v0_9 = 4459 := ⟨rfl, rfl⟩

/-- Job 1:11 (Pym 39, 1758). -/
def v0_10 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Gimel, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal]
  ]
theorem v0_10_pair : verseCount .Hebrew v0_10 = 39 ∧ verseTotal .Hebrew v0_10 = 1758 := ⟨rfl, rfl⟩

/-- Job 1:12 (Pym 62, 3298). -/
def v0_11 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.He, .Nun, .He],
    [.Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Resh, .Qof],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Shin, .Lamed, .Het],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Shin, .Tet, .NunFinal],
    [.Mem, .Ayin, .MemFinal],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_11_pair : verseCount .Hebrew v0_11 = 62 ∧ verseTotal .Hebrew v0_11 = 3298 := ⟨rfl, rfl⟩

/-- Job 1:13 (Pym 46, 2278). -/
def v0_12 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Bet, .Nun, .Yod, .Vav],
    [.Vav, .Bet, .Nun, .Tav, .Yod, .Vav],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh]
  ]
theorem v0_12_pair : verseCount .Hebrew v0_12 = 46 ∧ verseTotal .Hebrew v0_12 = 2278 := ⟨rfl, rfl⟩

/-- Job 1:14 (Pym 48, 3362). -/
def v0_13 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Alef, .KafFinal],
    [.Bet, .Alef],
    [.Alef, .Lamed],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.He, .Bet, .Qof, .Resh],
    [.He, .Yod, .Vav],
    [.Het, .Resh, .Shin, .Vav, .Tav],
    [.Vav, .He, .Alef, .Tav, .Nun, .Vav, .Tav],
    [.Resh, .Ayin, .Vav, .Tav],
    [.Ayin, .Lamed],
    [.Yod, .Dalet, .Yod, .He, .MemFinal]
  ]
theorem v0_13_pair : verseCount .Hebrew v0_13 = 48 ∧ verseTotal .Hebrew v0_13 = 3362 := ⟨rfl, rfl⟩

/-- Job 1:15 (Pym 52, 3116). -/
def v0_14 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Lamed],
    [.Shin, .Bet, .Alef],
    [.Vav, .Tav, .Qof, .Het, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Kaf, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Mem, .Lamed, .Tet, .He],
    [.Resh, .Qof],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_14_pair : verseCount .Hebrew v0_14 = 52 ∧ verseTotal .Hebrew v0_14 = 3116 := ⟨rfl, rfl⟩

/-- Job 1:16 (Pym 81, 3949). -/
def v0_15 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Zayin, .He],
    [.Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Shin],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Nun, .Pe, .Lamed, .He],
    [.Mem, .NunFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Bet, .Ayin, .Resh],
    [.Bet, .Tsadi, .Alef, .NunFinal],
    [.Vav, .Bet, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Alef, .Kaf, .Lamed, .MemFinal],
    [.Vav, .Alef, .Mem, .Lamed, .Tet, .He],
    [.Resh, .Qof],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_15_pair : verseCount .Hebrew v0_15 = 81 ∧ verseTotal .Hebrew v0_15 = 3949 := ⟨rfl, rfl⟩

/-- Job 1:17 (Pym 96, 5074). -/
def v0_16 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Dalet],
    [.Zayin, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Zayin, .He],
    [.Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Kaf, .Shin, .Dalet, .Yod, .MemFinal],
    [.Shin, .Mem, .Vav],
    [.Shin, .Lamed, .Shin, .He],
    [.Resh, .Alef, .Shin, .Yod, .MemFinal],
    [.Vav, .Yod, .Pe, .Shin, .Tet, .Vav],
    [.Ayin, .Lamed],
    [.He, .Gimel, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Yod, .Qof, .Het, .Vav, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.He, .Kaf, .Vav],
    [.Lamed, .Pe, .Yod],
    [.Het, .Resh, .Bet],
    [.Vav, .Alef, .Mem, .Lamed, .Tet, .He],
    [.Resh, .Qof],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_16_pair : verseCount .Hebrew v0_16 = 96 ∧ verseTotal .Hebrew v0_16 = 5074 := ⟨rfl, rfl⟩

/-- Job 1:18 (Pym 56, 2824). -/
def v0_17 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Zayin, .He],
    [.Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Zayin, .He],
    [.Bet, .Alef],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Vav, .Bet, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Alef, .Kaf, .Lamed, .Yod, .MemFinal],
    [.Vav, .Shin, .Tav, .Yod, .MemFinal],
    [.Yod, .Yod, .NunFinal],
    [.Bet, .Bet, .Yod, .Tav],
    [.Alef, .Het, .Yod, .He, .MemFinal],
    [.He, .Bet, .Kaf, .Vav, .Resh]
  ]
theorem v0_17_pair : verseCount .Hebrew v0_17 = 56 ∧ verseTotal .Hebrew v0_17 = 2824 := ⟨rfl, rfl⟩

/-- Job 1:19 (Pym 81, 3885). -/
def v0_18 : VerseOf .Hebrew := [
    [.Vav, .He, .Nun, .He],
    [.Resh, .Vav, .Het],
    [.Gimel, .Dalet, .Vav, .Lamed, .He],
    [.Bet, .Alef, .He],
    [.Mem, .Ayin, .Bet, .Resh],
    [.He, .Mem, .Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Gimel, .Ayin],
    [.Bet, .Alef, .Resh, .Bet, .Ayin],
    [.Pe, .Nun, .Vav, .Tav],
    [.He, .Bet, .Yod, .Tav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.He, .Nun, .Ayin, .Resh, .Yod, .MemFinal],
    [.Vav, .Yod, .Mem, .Vav, .Tav, .Vav],
    [.Vav, .Alef, .Mem, .Lamed, .Tet, .He],
    [.Resh, .Qof],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Bet, .Dalet, .Yod],
    [.Lamed, .He, .Gimel, .Yod, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_18_pair : verseCount .Hebrew v0_18 = 81 ∧ verseTotal .Hebrew v0_18 = 3885 := ⟨rfl, rfl⟩

/-- Job 1:20 (Pym 43, 3194). -/
def v0_19 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Qof, .Resh, .Ayin],
    [.Alef, .Tav],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Gimel, .Zayin],
    [.Alef, .Tav],
    [.Resh, .Alef, .Shin, .Vav],
    [.Vav, .Yod, .Pe, .Lamed],
    [.Alef, .Resh, .Tsadi, .He],
    [.Vav, .Yod, .Shin, .Tav, .Het, .Vav]
  ]
theorem v0_19_pair : verseCount .Hebrew v0_19 = 43 ∧ verseTotal .Hebrew v0_19 = 3194 := ⟨rfl, rfl⟩

/-- Job 1:21 (Pym 58, 3548). -/
def v0_20 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Resh, .MemFinal],
    [.Yod, .Tsadi, .Tav, .Yod],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Alef, .Mem, .Yod],
    [.Vav, .Ayin, .Resh, .MemFinal],
    [.Alef, .Shin, .Vav, .Bet],
    [.Shin, .Mem, .He],
    [.Yod, .He, .Vav, .He],
    [.Nun, .Tav, .NunFinal],
    [.Vav, .Yod, .He, .Vav, .He],
    [.Lamed, .Qof, .Het],
    [.Yod, .He, .Yod],
    [.Shin, .MemFinal],
    [.Yod, .He, .Vav, .He],
    [.Mem, .Bet, .Resh, .KafFinal]
  ]
theorem v0_20_pair : verseCount .Hebrew v0_20 = 58 ∧ verseTotal .Hebrew v0_20 = 3548 := ⟨rfl, rfl⟩

/-- Job 1:22 (Pym 31, 1696). -/
def v0_21 : VerseOf .Hebrew := [
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Tav, .NunFinal],
    [.Tav, .Pe, .Lamed, .He],
    [.Lamed, .Alef, .Lamed, .He, .Yod, .MemFinal]
  ]
theorem v0_21_pair : verseCount .Hebrew v0_21 = 31 ∧ verseTotal .Hebrew v0_21 = 1696 := ⟨rfl, rfl⟩

/-- Job 2:1 (Pym 61, 2490). -/
def v0_22 : VerseOf .Hebrew := [
    [.Vav, .Yod, .He, .Yod],
    [.He, .Yod, .Vav, .MemFinal],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Bet, .Nun, .Yod],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Lamed, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Bet, .Vav, .Alef],
    [.Gimel, .MemFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Bet, .Tav, .Kaf, .MemFinal],
    [.Lamed, .He, .Tav, .Yod, .Tsadi, .Bet],
    [.Ayin, .Lamed],
    [.Yod, .He, .Vav, .He]
  ]
theorem v0_22_pair : verseCount .Hebrew v0_22 = 61 ∧ verseTotal .Hebrew v0_22 = 2490 := ⟨rfl, rfl⟩

/-- Job 2:2 (Pym 58, 3483). -/
def v0_23 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.Alef, .Yod],
    [.Mem, .Zayin, .He],
    [.Tav, .Bet, .Alef],
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Mem, .Shin, .Tet],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Mem, .He, .Tav, .He, .Lamed, .KafFinal],
    [.Bet, .He]
  ]
theorem v0_23_pair : verseCount .Hebrew v0_23 = 58 ∧ verseTotal .Hebrew v0_23 = 3483 := ⟨rfl, rfl⟩

/-- Job 2:3 (Pym 100, 6535). -/
def v0_24 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.He, .Shin, .Mem, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Alef, .Lamed],
    [.Ayin, .Bet, .Dalet, .Yod],
    [.Alef, .Yod, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .He, .Vav],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Yod, .Shin],
    [.Tav, .MemFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Yod, .Resh, .Alef],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Samekh, .Resh],
    [.Mem, .Resh, .Ayin],
    [.Vav, .Ayin, .Dalet, .Nun, .Vav],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Tav, .Mem, .Tav, .Vav],
    [.Vav, .Tav, .Samekh, .Yod, .Tav, .Nun, .Yod],
    [.Bet, .Vav],
    [.Lamed, .Bet, .Lamed, .Ayin, .Vav],
    [.Het, .Nun, .MemFinal]
  ]
theorem v0_24_pair : verseCount .Hebrew v0_24 = 100 ∧ verseTotal .Hebrew v0_24 = 6535 := ⟨rfl, rfl⟩

/-- Job 2:4 (Pym 48, 3682). -/
def v0_25 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.He, .Shin, .Tet, .NunFinal],
    [.Alef, .Tav],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Ayin, .Vav, .Resh],
    [.Bet, .Ayin, .Dalet],
    [.Ayin, .Vav, .Resh],
    [.Vav, .Kaf, .Lamed],
    [.Alef, .Shin, .Resh],
    [.Lamed, .Alef, .Yod, .Shin],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Ayin, .Dalet],
    [.Nun, .Pe, .Shin, .Vav]
  ]
theorem v0_25_pair : verseCount .Hebrew v0_25 = 48 ∧ verseTotal .Hebrew v0_25 = 3682 := ⟨rfl, rfl⟩

/-- Job 2:5 (Pym 43, 1876). -/
def v0_26 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Het],
    [.Nun, .Alef],
    [.Yod, .Dalet, .KafFinal],
    [.Vav, .Gimel, .Ayin],
    [.Alef, .Lamed],
    [.Ayin, .Tsadi, .Mem, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Bet, .Shin, .Resh, .Vav],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Yod, .Bet, .Resh, .Kaf, .KafFinal]
  ]
theorem v0_26_pair : verseCount .Hebrew v0_26 = 43 ∧ verseTotal .Hebrew v0_26 = 1876 := ⟨rfl, rfl⟩

/-- Job 2:6 (Pym 33, 2173). -/
def v0_27 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Yod, .He, .Vav, .He],
    [.Alef, .Lamed],
    [.He, .Shin, .Tet, .NunFinal],
    [.He, .Nun, .Vav],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.Alef, .KafFinal],
    [.Alef, .Tav],
    [.Nun, .Pe, .Shin, .Vav],
    [.Shin, .Mem, .Resh]
  ]
theorem v0_27_pair : verseCount .Hebrew v0_27 = 33 ∧ verseTotal .Hebrew v0_27 = 2173 := ⟨rfl, rfl⟩

/-- Job 2:7 (Pym 48, 2841). -/
def v0_28 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Tsadi, .Alef],
    [.He, .Shin, .Tet, .NunFinal],
    [.Mem, .Alef, .Tav],
    [.Pe, .Nun, .Yod],
    [.Yod, .He, .Vav, .He],
    [.Vav, .Yod, .KafFinal],
    [.Alef, .Tav],
    [.Alef, .Yod, .Vav, .Bet],
    [.Bet, .Shin, .Het, .Yod, .NunFinal],
    [.Resh, .Ayin],
    [.Mem, .Kaf, .PeFinal],
    [.Resh, .Gimel, .Lamed, .Vav],
    [.Ayin, .Dalet],
    [.Qof, .Dalet, .Qof, .Dalet, .Vav]
  ]
theorem v0_28_pair : verseCount .Hebrew v0_28 = 48 ∧ verseTotal .Hebrew v0_28 = 2841 := ⟨rfl, rfl⟩

/-- Job 2:8 (Pym 32, 2362). -/
def v0_29 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Qof, .Het],
    [.Lamed, .Vav],
    [.Het, .Resh, .Shin],
    [.Lamed, .He, .Tav, .Gimel, .Resh, .Dalet],
    [.Bet, .Vav],
    [.Vav, .He, .Vav, .Alef],
    [.Yod, .Shin, .Bet],
    [.Bet, .Tav, .Vav, .KafFinal],
    [.He, .Alef, .Pe, .Resh]
  ]
theorem v0_29_pair : verseCount .Hebrew v0_29 = 32 ∧ verseTotal .Hebrew v0_29 = 2362 := ⟨rfl, rfl⟩

/-- Job 2:9 (Pym 35, 3265). -/
def v0_30 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Lamed, .Vav],
    [.Alef, .Shin, .Tav, .Vav],
    [.Ayin, .Dalet, .KafFinal],
    [.Mem, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Tav, .Mem, .Tav, .KafFinal],
    [.Bet, .Resh, .KafFinal],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Mem, .Tav]
  ]
theorem v0_30_pair : verseCount .Hebrew v0_30 = 35 ∧ verseTotal .Hebrew v0_30 = 3265 := ⟨rfl, rfl⟩

/-- Job 2:10 (Pym 81, 5448). -/
def v0_31 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .He],
    [.Kaf, .Dalet, .Bet, .Resh],
    [.Alef, .Het, .Tav],
    [.He, .Nun, .Bet, .Lamed, .Vav, .Tav],
    [.Tav, .Dalet, .Bet, .Resh, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Tav],
    [.He, .Tet, .Vav, .Bet],
    [.Nun, .Qof, .Bet, .Lamed],
    [.Mem, .Alef, .Tav],
    [.He, .Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.He, .Resh, .Ayin],
    [.Lamed, .Alef],
    [.Nun, .Qof, .Bet, .Lamed],
    [.Bet, .Kaf, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Lamed, .Alef],
    [.Het, .Tet, .Alef],
    [.Alef, .Yod, .Vav, .Bet],
    [.Bet, .Shin, .Pe, .Tav, .Yod, .Vav]
  ]
theorem v0_31_pair : verseCount .Hebrew v0_31 = 81 ∧ verseTotal .Hebrew v0_31 = 5448 := ⟨rfl, rfl⟩

/-- Job 2:11 (Pym 108, 6006). -/
def v0_32 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Lamed, .Shin, .Tav],
    [.Resh, .Ayin, .Yod],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Tav],
    [.Kaf, .Lamed],
    [.He, .Resh, .Ayin, .He],
    [.He, .Zayin, .Alef, .Tav],
    [.He, .Bet, .Alef, .He],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Bet, .Alef, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Mem, .Qof, .Mem, .Vav],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Bet, .Lamed, .Dalet, .Dalet],
    [.He, .Shin, .Vav, .Het, .Yod],
    [.Vav, .Tsadi, .Vav, .Pe, .Resh],
    [.He, .Nun, .Ayin, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Vav, .Ayin, .Dalet, .Vav],
    [.Yod, .Het, .Dalet, .Vav],
    [.Lamed, .Bet, .Vav, .Alef],
    [.Lamed, .Nun, .Vav, .Dalet],
    [.Lamed, .Vav],
    [.Vav, .Lamed, .Nun, .Het, .Mem, .Vav]
  ]
theorem v0_32_pair : verseCount .Hebrew v0_32 = 108 ∧ verseTotal .Hebrew v0_32 = 6006 := ⟨rfl, rfl⟩

/-- Job 2:12 (Pym 77, 4673). -/
def v0_33 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Alef, .Tav],
    [.Ayin, .Yod, .Nun, .Yod, .He, .MemFinal],
    [.Mem, .Resh, .Het, .Vav, .Qof],
    [.Vav, .Lamed, .Alef],
    [.He, .Kaf, .Yod, .Resh, .He, .Vav],
    [.Vav, .Yod, .Shin, .Alef, .Vav],
    [.Qof, .Vav, .Lamed, .MemFinal],
    [.Vav, .Yod, .Bet, .Kaf, .Vav],
    [.Vav, .Yod, .Qof, .Resh, .Ayin, .Vav],
    [.Alef, .Yod, .Shin],
    [.Mem, .Ayin, .Lamed, .Vav],
    [.Vav, .Yod, .Zayin, .Resh, .Qof, .Vav],
    [.Ayin, .Pe, .Resh],
    [.Ayin, .Lamed],
    [.Resh, .Alef, .Shin, .Yod, .He, .MemFinal],
    [.He, .Shin, .Mem, .Yod, .Mem, .He]
  ]
theorem v0_33_pair : verseCount .Hebrew v0_33 = 77 ∧ verseTotal .Hebrew v0_33 = 4673 := ⟨rfl, rfl⟩

/-- Job 2:13 (Pym 61, 4081). -/
def v0_34 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Bet, .Vav],
    [.Alef, .Tav, .Vav],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Bet, .Ayin, .Tav],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin, .Tav],
    [.Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Dalet, .Bet, .Resh],
    [.Kaf, .Yod],
    [.Resh, .Alef, .Vav],
    [.Kaf, .Yod],
    [.Gimel, .Dalet, .Lamed],
    [.He, .Kaf, .Alef, .Bet],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_34_pair : verseCount .Hebrew v0_34 = 61 ∧ verseTotal .Hebrew v0_34 = 4081 := ⟨rfl, rfl⟩

/-- Job 3:1 (Pym 30, 1937). -/
def v0_35 : VerseOf .Hebrew := [
    [.Alef, .Het, .Resh, .Yod],
    [.Kaf, .NunFinal],
    [.Pe, .Tav, .Het],
    [.Alef, .Yod, .Vav, .Bet],
    [.Alef, .Tav],
    [.Pe, .Yod, .He, .Vav],
    [.Vav, .Yod, .Qof, .Lamed, .Lamed],
    [.Alef, .Tav],
    [.Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_35_pair : verseCount .Hebrew v0_35 = 30 ∧ verseTotal .Hebrew v0_35 = 1937 := ⟨rfl, rfl⟩

/-- Job 3:2 (Pym 13, 412). -/
def v0_36 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_36_pair : verseCount .Hebrew v0_36 = 13 ∧ verseTotal .Hebrew v0_36 = 412 := ⟨rfl, rfl⟩

/-- Job 3:3 (Pym 28, 864). -/
def v0_37 : VerseOf .Hebrew := [
    [.Yod, .Alef, .Bet, .Dalet],
    [.Yod, .Vav, .MemFinal],
    [.Alef, .Vav, .Lamed, .Dalet],
    [.Bet, .Vav],
    [.Vav, .He, .Lamed, .Yod, .Lamed, .He],
    [.Alef, .Mem, .Resh],
    [.He, .Resh, .He],
    [.Gimel, .Bet, .Resh]
  ]
theorem v0_37_pair : verseCount .Hebrew v0_37 = 28 ∧ verseTotal .Hebrew v0_37 = 864 := ⟨rfl, rfl⟩

/-- Job 3:4 (Pym 45, 2178). -/
def v0_38 : VerseOf .Hebrew := [
    [.He, .Yod, .Vav, .MemFinal],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Resh, .Shin, .He, .Vav],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Mem, .Ayin, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Vav, .Pe, .Ayin],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Nun, .He, .Resh, .He]
  ]
theorem v0_38_pair : verseCount .Hebrew v0_38 = 45 ∧ verseTotal .Hebrew v0_38 = 2178 := ⟨rfl, rfl⟩

/-- Job 3:5 (Pym 42, 3045). -/
def v0_39 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Alef, .Lamed, .He, .Vav],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Tav, .Shin, .Kaf, .NunFinal],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Ayin, .Nun, .Nun, .He],
    [.Yod, .Bet, .Ayin, .Tav, .He, .Vav],
    [.Kaf, .Mem, .Resh, .Yod, .Resh, .Yod],
    [.Yod, .Vav, .MemFinal]
  ]
theorem v0_39_pair : verseCount .Hebrew v0_39 = 42 ∧ verseTotal .Hebrew v0_39 = 3045 := ⟨rfl, rfl⟩

/-- Job 3:6 (Pym 44, 1501). -/
def v0_40 : VerseOf .Hebrew := [
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Yod, .Qof, .Het, .He, .Vav],
    [.Alef, .Pe, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Het, .Dalet],
    [.Bet, .Yod, .Mem, .Yod],
    [.Shin, .Nun, .He],
    [.Bet, .Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Resh, .Het, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Yod, .Bet, .Alef]
  ]
theorem v0_40_pair : verseCount .Hebrew v0_40 = 44 ∧ verseTotal .Hebrew v0_40 = 1501 := ⟨rfl, rfl⟩

/-- Job 3:7 (Pym 31, 1012). -/
def v0_41 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.He, .Lamed, .Yod, .Lamed, .He],
    [.He, .He, .Vav, .Alef],
    [.Yod, .He, .Yod],
    [.Gimel, .Lamed, .Mem, .Vav, .Dalet],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Alef],
    [.Resh, .Nun, .Nun, .He],
    [.Bet, .Vav]
  ]
theorem v0_41_pair : verseCount .Hebrew v0_41 = 31 ∧ verseTotal .Hebrew v0_41 = 1012 := ⟨rfl, rfl⟩

/-- Job 3:8 (Pym 27, 2095). -/
def v0_42 : VerseOf .Hebrew := [
    [.Yod, .Qof, .Bet, .He, .Vav],
    [.Alef, .Resh, .Resh, .Yod],
    [.Yod, .Vav, .MemFinal],
    [.He, .Ayin, .Tav, .Yod, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Resh, .Resh],
    [.Lamed, .Vav, .Yod, .Tav, .NunFinal]
  ]
theorem v0_42_pair : verseCount .Hebrew v0_42 = 27 ∧ verseTotal .Hebrew v0_42 = 2095 := ⟨rfl, rfl⟩

/-- Job 3:9 (Pym 41, 2331). -/
def v0_43 : VerseOf .Hebrew := [
    [.Yod, .Het, .Shin, .Kaf, .Vav],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod],
    [.Nun, .Shin, .Pe, .Vav],
    [.Yod, .Qof, .Vav],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Vav, .Alef, .Lamed],
    [.Yod, .Resh, .Alef, .He],
    [.Bet, .Ayin, .Pe, .Ayin, .Pe, .Yod],
    [.Shin, .Het, .Resh]
  ]
theorem v0_43_pair : verseCount .Hebrew v0_43 = 41 ∧ verseTotal .Hebrew v0_43 = 2331 := ⟨rfl, rfl⟩

/-- Job 3:10 (Pym 28, 1835). -/
def v0_44 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Samekh, .Gimel, .Resh],
    [.Dalet, .Lamed, .Tav, .Yod],
    [.Bet, .Tet, .Nun, .Yod],
    [.Vav, .Yod, .Samekh, .Tav, .Resh],
    [.Ayin, .Mem, .Lamed],
    [.Mem, .Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_44_pair : verseCount .Hebrew v0_44 = 28 ∧ verseTotal .Hebrew v0_44 = 1835 := ⟨rfl, rfl⟩

/-- Job 3:11 (Pym 27, 1539). -/
def v0_45 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Lamed, .Alef],
    [.Mem, .Resh, .Het, .MemFinal],
    [.Alef, .Mem, .Vav, .Tav],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Yod, .Tsadi, .Alef, .Tav, .Yod],
    [.Vav, .Alef, .Gimel, .Vav, .Ayin]
  ]
theorem v0_45_pair : verseCount .Hebrew v0_45 = 27 ∧ verseTotal .Hebrew v0_45 = 1539 := ⟨rfl, rfl⟩

/-- Job 3:12 (Pym 28, 1198). -/
def v0_46 : VerseOf .Hebrew := [
    [.Mem, .Dalet, .Vav, .Ayin],
    [.Qof, .Dalet, .Mem, .Vav, .Nun, .Yod],
    [.Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Vav, .Mem, .He],
    [.Shin, .Dalet, .Yod, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Nun, .Qof]
  ]
theorem v0_46_pair : verseCount .Hebrew v0_46 = 28 ∧ verseTotal .Hebrew v0_46 = 1198 := ⟨rfl, rfl⟩

/-- Job 3:13 (Pym 29, 2551). -/
def v0_47 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Shin, .Qof, .Vav, .Tet],
    [.Yod, .Shin, .Nun, .Tav, .Yod],
    [.Alef, .Zayin],
    [.Yod, .Nun, .Vav, .Het],
    [.Lamed, .Yod]
  ]
theorem v0_47_pair : verseCount .Hebrew v0_47 = 29 ∧ verseTotal .Hebrew v0_47 = 2551 := ⟨rfl, rfl⟩

/-- Job 3:14 (Pym 28, 1526). -/
def v0_48 : VerseOf .Hebrew := [
    [.Ayin, .MemFinal],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Vav, .Yod, .Ayin, .Tsadi, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.He, .Bet, .Nun, .Yod, .MemFinal],
    [.Het, .Resh, .Bet, .Vav, .Tav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_48_pair : verseCount .Hebrew v0_48 = 28 ∧ verseTotal .Hebrew v0_48 = 1526 := ⟨rfl, rfl⟩

/-- Job 3:15 (Pym 29, 1539). -/
def v0_49 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Ayin, .MemFinal],
    [.Shin, .Resh, .Yod, .MemFinal],
    [.Zayin, .He, .Bet],
    [.Lamed, .He, .MemFinal],
    [.He, .Mem, .Mem, .Lamed, .Alef, .Yod, .MemFinal],
    [.Bet, .Tav, .Yod, .He, .MemFinal],
    [.Kaf, .Samekh, .PeFinal]
  ]
theorem v0_49_pair : verseCount .Hebrew v0_49 = 29 ∧ verseTotal .Hebrew v0_49 = 1539 := ⟨rfl, rfl⟩

/-- Job 3:16 (Pym 30, 989). -/
def v0_50 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Kaf, .Nun, .Pe, .Lamed],
    [.Tet, .Mem, .Vav, .NunFinal],
    [.Lamed, .Alef],
    [.Alef, .He, .Yod, .He],
    [.Kaf, .Ayin, .Lamed, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Alef, .Vav, .Resh]
  ]
theorem v0_50_pair : verseCount .Hebrew v0_50 = 30 ∧ verseTotal .Hebrew v0_50 = 989 := ⟨rfl, rfl⟩

/-- Job 3:17 (Pym 29, 1775). -/
def v0_51 : VerseOf .Hebrew := [
    [.Shin, .MemFinal],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Het, .Dalet, .Lamed, .Vav],
    [.Resh, .Gimel, .Zayin],
    [.Vav, .Shin, .MemFinal],
    [.Yod, .Nun, .Vav, .Het, .Vav],
    [.Yod, .Gimel, .Yod, .Ayin, .Yod],
    [.Kaf, .Het]
  ]
theorem v0_51_pair : verseCount .Hebrew v0_51 = 29 ∧ verseTotal .Hebrew v0_51 = 1775 := ⟨rfl, rfl⟩

/-- Job 3:18 (Pym 26, 1686). -/
def v0_52 : VerseOf .Hebrew := [
    [.Yod, .Het, .Dalet],
    [.Alef, .Samekh, .Yod, .Resh, .Yod, .MemFinal],
    [.Shin, .Alef, .Nun, .Nun, .Vav],
    [.Lamed, .Alef],
    [.Shin, .Mem, .Ayin, .Vav],
    [.Qof, .Vav, .Lamed],
    [.Nun, .Gimel, .Shin]
  ]
theorem v0_52_pair : verseCount .Hebrew v0_52 = 26 ∧ verseTotal .Hebrew v0_52 = 1686 := ⟨rfl, rfl⟩

/-- Job 3:19 (Pym 27, 1151). -/
def v0_53 : VerseOf .Hebrew := [
    [.Qof, .Tet, .NunFinal],
    [.Vav, .Gimel, .Dalet, .Vav, .Lamed],
    [.Shin, .MemFinal],
    [.He, .Vav, .Alef],
    [.Vav, .Ayin, .Bet, .Dalet],
    [.Het, .Pe, .Shin, .Yod],
    [.Mem, .Alef, .Dalet, .Nun, .Yod, .Vav]
  ]
theorem v0_53_pair : verseCount .Hebrew v0_53 = 27 ∧ verseTotal .Hebrew v0_53 = 1151 := ⟨rfl, rfl⟩

/-- Job 3:20 (Pym 25, 1696). -/
def v0_54 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Yod, .Tav, .NunFinal],
    [.Lamed, .Ayin, .Mem, .Lamed],
    [.Alef, .Vav, .Resh],
    [.Vav, .Het, .Yod, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Yod],
    [.Nun, .Pe, .Shin]
  ]
theorem v0_54_pair : verseCount .Hebrew v0_54 = 25 ∧ verseTotal .Hebrew v0_54 = 1696 := ⟨rfl, rfl⟩

/-- Job 3:21 (Pym 31, 1272). -/
def v0_55 : VerseOf .Hebrew := [
    [.He, .Mem, .Het, .Kaf, .Yod, .MemFinal],
    [.Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Vav],
    [.Vav, .Yod, .Het, .Pe, .Resh, .He, .Vav],
    [.Mem, .Mem, .Tet, .Mem, .Vav, .Nun, .Yod, .MemFinal]
  ]
theorem v0_55_pair : verseCount .Hebrew v0_55 = 31 ∧ verseTotal .Hebrew v0_55 = 1272 := ⟨rfl, rfl⟩

/-- Job 3:22 (Pym 27, 1592). -/
def v0_56 : VerseOf .Hebrew := [
    [.He, .Shin, .Mem, .Het, .Yod, .MemFinal],
    [.Alef, .Lamed, .Yod],
    [.Gimel, .Yod, .Lamed],
    [.Yod, .Shin, .Yod, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Yod, .Mem, .Tsadi, .Alef, .Vav],
    [.Qof, .Bet, .Resh]
  ]
theorem v0_56_pair : verseCount .Hebrew v0_56 = 27 ∧ verseTotal .Hebrew v0_56 = 1592 := ⟨rfl, rfl⟩

/-- Job 3:23 (Pym 28, 1901). -/
def v0_57 : VerseOf .Hebrew := [
    [.Lamed, .Gimel, .Bet, .Resh],
    [.Alef, .Shin, .Resh],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Nun, .Samekh, .Tav, .Resh, .He],
    [.Vav, .Yod, .Samekh, .KafFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Bet, .Ayin, .Dalet, .Vav]
  ]
theorem v0_57_pair : verseCount .Hebrew v0_57 = 28 ∧ verseTotal .Hebrew v0_57 = 1901 := ⟨rfl, rfl⟩

/-- Job 3:24 (Pym 32, 2426). -/
def v0_58 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Lamed, .Het, .Mem, .Yod],
    [.Alef, .Nun, .Het, .Tav, .Yod],
    [.Tav, .Bet, .Alef],
    [.Vav, .Yod, .Tav, .Kaf, .Vav],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Shin, .Alef, .Gimel, .Tav, .Yod]
  ]
theorem v0_58_pair : verseCount .Hebrew v0_58 = 32 ∧ verseTotal .Hebrew v0_58 = 2426 := ⟨rfl, rfl⟩

/-- Job 3:25 (Pym 31, 2294). -/
def v0_59 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Pe, .Het, .Dalet],
    [.Pe, .Het, .Dalet, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Tav, .Yod, .Nun, .Yod],
    [.Vav, .Alef, .Shin, .Resh],
    [.Yod, .Gimel, .Resh, .Tav, .Yod],
    [.Yod, .Bet, .Alef],
    [.Lamed, .Yod]
  ]
theorem v0_59_pair : verseCount .Hebrew v0_59 = 31 ∧ verseTotal .Hebrew v0_59 = 2294 := ⟨rfl, rfl⟩

/-- Job 3:26 (Pym 29, 2367). -/
def v0_60 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Shin, .Lamed, .Vav, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Shin, .Qof, .Tet, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Het, .Tav, .Yod],
    [.Vav, .Yod, .Bet, .Alef],
    [.Resh, .Gimel, .Zayin]
  ]
theorem v0_60_pair : verseCount .Hebrew v0_60 = 29 ∧ verseTotal .Hebrew v0_60 = 2367 := ⟨rfl, rfl⟩

/-- Job 4:1 (Pym 20, 1036). -/
def v0_61 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_61_pair : verseCount .Hebrew v0_61 = 20 ∧ verseTotal .Hebrew v0_61 = 1036 := ⟨rfl, rfl⟩

/-- Job 4:2 (Pym 30, 1437). -/
def v0_62 : VerseOf .Hebrew := [
    [.He, .Nun, .Samekh, .He],
    [.Dalet, .Bet, .Resh],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Tav, .Lamed, .Alef, .He],
    [.Vav, .Ayin, .Tsadi, .Resh],
    [.Bet, .Mem, .Lamed, .Yod, .NunFinal],
    [.Mem, .Yod],
    [.Yod, .Vav, .Kaf, .Lamed]
  ]
theorem v0_62_pair : verseCount .Hebrew v0_62 = 30 ∧ verseTotal .Hebrew v0_62 = 1437 := ⟨rfl, rfl⟩

/-- Job 4:3 (Pym 24, 2253). -/
def v0_63 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Yod, .Samekh, .Resh, .Tav],
    [.Resh, .Bet, .Yod, .MemFinal],
    [.Vav, .Yod, .Dalet, .Yod, .MemFinal],
    [.Resh, .Pe, .Vav, .Tav],
    [.Tav, .Het, .Zayin, .Qof]
  ]
theorem v0_63_pair : verseCount .Hebrew v0_63 = 24 ∧ verseTotal .Hebrew v0_63 = 2253 := ⟨rfl, rfl⟩

/-- Job 4:4 (Pym 29, 2177). -/
def v0_64 : VerseOf .Hebrew := [
    [.Kaf, .Vav, .Shin, .Lamed],
    [.Yod, .Qof, .Yod, .Mem, .Vav, .NunFinal],
    [.Mem, .Lamed, .Yod, .KafFinal],
    [.Vav, .Bet, .Resh, .Kaf, .Yod, .MemFinal],
    [.Kaf, .Resh, .Ayin, .Vav, .Tav],
    [.Tav, .Alef, .Mem, .TsadiFinal]
  ]
theorem v0_64_pair : verseCount .Hebrew v0_64 = 29 ∧ verseTotal .Hebrew v0_64 = 2177 := ⟨rfl, rfl⟩

/-- Job 4:5 (Pym 29, 2432). -/
def v0_65 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Tav, .Bet, .Vav, .Alef],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Vav, .Tav, .Lamed, .Alef],
    [.Tav, .Gimel, .Ayin],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Vav, .Tav, .Bet, .He, .Lamed]
  ]
theorem v0_65_pair : verseCount .Hebrew v0_65 = 29 ∧ verseTotal .Hebrew v0_65 = 2432 := ⟨rfl, rfl⟩

/-- Job 4:6 (Pym 26, 2823). -/
def v0_66 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Yod, .Resh, .Alef, .Tav, .KafFinal],
    [.Kaf, .Samekh, .Lamed, .Tav, .KafFinal],
    [.Tav, .Qof, .Vav, .Tav, .KafFinal],
    [.Vav, .Tav, .MemFinal],
    [.Dalet, .Resh, .Kaf, .Yod, .KafFinal]
  ]
theorem v0_66_pair : verseCount .Hebrew v0_66 = 26 ∧ verseTotal .Hebrew v0_66 = 2823 := ⟨rfl, rfl⟩

/-- Job 4:7 (Pym 31, 1257). -/
def v0_67 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Nun, .Qof, .Yod],
    [.Alef, .Bet, .Dalet],
    [.Vav, .Alef, .Yod, .Pe, .He],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Nun, .Kaf, .Het, .Dalet, .Vav]
  ]
theorem v0_67_pair : verseCount .Hebrew v0_67 = 31 ∧ verseTotal .Hebrew v0_67 = 1257 := ⟨rfl, rfl⟩

/-- Job 4:8 (Pym 30, 2561). -/
def v0_68 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Het, .Resh, .Shin, .Yod],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Zayin, .Resh, .Ayin, .Yod],
    [.Ayin, .Mem, .Lamed],
    [.Yod, .Qof, .Tsadi, .Resh, .He, .Vav]
  ]
theorem v0_68_pair : verseCount .Hebrew v0_68 = 30 ∧ verseTotal .Hebrew v0_68 = 2561 := ⟨rfl, rfl⟩

/-- Job 4:9 (Pym 26, 1308). -/
def v0_69 : VerseOf .Hebrew := [
    [.Mem, .Nun, .Shin, .Mem, .Tav],
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Alef, .Bet, .Dalet, .Vav],
    [.Vav, .Mem, .Resh, .Vav, .Het],
    [.Alef, .Pe, .Vav],
    [.Yod, .Kaf, .Lamed, .Vav]
  ]
theorem v0_69_pair : verseCount .Hebrew v0_69 = 26 ∧ verseTotal .Hebrew v0_69 = 1308 := ⟨rfl, rfl⟩

/-- Job 4:10 (Pym 29, 2652). -/
def v0_70 : VerseOf .Hebrew := [
    [.Shin, .Alef, .Gimel, .Tav],
    [.Alef, .Resh, .Yod, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Shin, .Het, .Lamed],
    [.Vav, .Shin, .Nun, .Yod],
    [.Kaf, .Pe, .Yod, .Resh, .Yod, .MemFinal],
    [.Nun, .Tav, .Ayin, .Vav]
  ]
theorem v0_70_pair : verseCount .Hebrew v0_70 = 29 ∧ verseTotal .Hebrew v0_70 = 2652 := ⟨rfl, rfl⟩

/-- Job 4:11 (Pym 27, 1529). -/
def v0_71 : VerseOf .Hebrew := [
    [.Lamed, .Yod, .Shin],
    [.Alef, .Bet, .Dalet],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Bet, .Nun, .Yod],
    [.Lamed, .Bet, .Yod, .Alef],
    [.Yod, .Tav, .Pe, .Resh, .Dalet, .Vav]
  ]
theorem v0_71_pair : verseCount .Hebrew v0_71 = 27 ∧ verseTotal .Hebrew v0_71 = 1529 := ⟨rfl, rfl⟩

/-- Job 4:12 (Pym 26, 1431). -/
def v0_72 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .Yod],
    [.Dalet, .Bet, .Resh],
    [.Yod, .Gimel, .Nun, .Bet],
    [.Vav, .Tav, .Qof, .Het],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Shin, .Mem, .TsadiFinal],
    [.Mem, .Nun, .He, .Vav]
  ]
theorem v0_72_pair : verseCount .Hebrew v0_72 = 26 ∧ verseTotal .Hebrew v0_72 = 1431 := ⟨rfl, rfl⟩

/-- Job 4:13 (Pym 33, 2410). -/
def v0_73 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Ayin, .Pe, .Yod, .MemFinal],
    [.Mem, .Het, .Zayin, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Yod, .Lamed, .He],
    [.Bet, .Nun, .Pe, .Lamed],
    [.Tav, .Resh, .Dalet, .Mem, .He],
    [.Ayin, .Lamed],
    [.Alef, .Nun, .Shin, .Yod, .MemFinal]
  ]
theorem v0_73_pair : verseCount .Hebrew v0_73 = 33 ∧ verseTotal .Hebrew v0_73 = 2410 := ⟨rfl, rfl⟩

/-- Job 4:14 (Pym 27, 1669). -/
def v0_74 : VerseOf .Hebrew := [
    [.Pe, .Het, .Dalet],
    [.Qof, .Resh, .Alef, .Nun, .Yod],
    [.Vav, .Resh, .Ayin, .Dalet, .He],
    [.Vav, .Resh, .Bet],
    [.Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod],
    [.He, .Pe, .Het, .Yod, .Dalet]
  ]
theorem v0_74_pair : verseCount .Hebrew v0_74 = 27 ∧ verseTotal .Hebrew v0_74 = 1669 := ⟨rfl, rfl⟩

/-- Job 4:15 (Pym 25, 2770). -/
def v0_75 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Vav, .Het],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Yod, .Het, .Lamed, .PeFinal],
    [.Tav, .Samekh, .Mem, .Resh],
    [.Shin, .Ayin, .Resh, .Tav],
    [.Bet, .Shin, .Resh, .Yod]
  ]
theorem v0_75_pair : verseCount .Hebrew v0_75 = 25 ∧ verseTotal .Hebrew v0_75 = 2770 := ⟨rfl, rfl⟩

/-- Job 4:16 (Pym 41, 2014). -/
def v0_76 : VerseOf .Hebrew := [
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Kaf, .Yod, .Resh],
    [.Mem, .Resh, .Alef, .He, .Vav],
    [.Tav, .Mem, .Vav, .Nun, .He],
    [.Lamed, .Nun, .Gimel, .Dalet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Dalet, .Mem, .Mem, .He],
    [.Vav, .Qof, .Vav, .Lamed],
    [.Alef, .Shin, .Mem, .Ayin]
  ]
theorem v0_76_pair : verseCount .Hebrew v0_76 = 41 ∧ verseTotal .Hebrew v0_76 = 2014 := ⟨rfl, rfl⟩

/-- Job 4:17 (Pym 28, 1539). -/
def v0_77 : VerseOf .Hebrew := [
    [.He, .Alef, .Nun, .Vav, .Shin],
    [.Mem, .Alef, .Lamed, .Vav, .He],
    [.Yod, .Tsadi, .Dalet, .Qof],
    [.Alef, .MemFinal],
    [.Mem, .Ayin, .Shin, .He, .Vav],
    [.Yod, .Tet, .He, .Resh],
    [.Gimel, .Bet, .Resh]
  ]
theorem v0_77_pair : verseCount .Hebrew v0_77 = 28 ∧ verseTotal .Hebrew v0_77 = 1539 := ⟨rfl, rfl⟩

/-- Job 4:18 (Pym 31, 1206). -/
def v0_78 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Bet, .Ayin, .Bet, .Dalet, .Yod, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Vav, .Bet, .Mem, .Lamed, .Alef, .Kaf, .Yod, .Vav],
    [.Yod, .Shin, .Yod, .MemFinal],
    [.Tav, .He, .Lamed, .He]
  ]
theorem v0_78_pair : verseCount .Hebrew v0_78 = 31 ∧ verseTotal .Hebrew v0_78 = 1206 := ⟨rfl, rfl⟩

/-- Job 4:19 (Pym 36, 2715). -/
def v0_79 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Shin, .Kaf, .Nun, .Yod],
    [.Bet, .Tav, .Yod],
    [.Het, .Mem, .Resh],
    [.Alef, .Shin, .Resh],
    [.Bet, .Ayin, .Pe, .Resh],
    [.Yod, .Samekh, .Vav, .Dalet, .MemFinal],
    [.Yod, .Dalet, .Kaf, .Alef, .Vav, .MemFinal],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Ayin, .Shin]
  ]
theorem v0_79_pair : verseCount .Hebrew v0_79 = 36 ∧ verseTotal .Hebrew v0_79 = 2715 := ⟨rfl, rfl⟩

/-- Job 4:20 (Pym 29, 1753). -/
def v0_80 : VerseOf .Hebrew := [
    [.Mem, .Bet, .Qof, .Resh],
    [.Lamed, .Ayin, .Resh, .Bet],
    [.Yod, .Kaf, .Tav, .Vav],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Mem, .Shin, .Yod, .MemFinal],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v0_80_pair : verseCount .Hebrew v0_80 = 29 ∧ verseTotal .Hebrew v0_80 = 1753 := ⟨rfl, rfl⟩

/-- Job 4:21 (Pym 25, 1482). -/
def v0_81 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Nun, .Samekh, .Ayin],
    [.Yod, .Tav, .Resh, .MemFinal],
    [.Bet, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Bet, .Het, .Kaf, .Mem, .He]
  ]
theorem v0_81_pair : verseCount .Hebrew v0_81 = 25 ∧ verseTotal .Hebrew v0_81 = 1482 := ⟨rfl, rfl⟩

/-- Job 5:1 (Pym 27, 1929). -/
def v0_82 : VerseOf .Hebrew := [
    [.Qof, .Resh, .Alef],
    [.Nun, .Alef],
    [.He, .Yod, .Shin],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Yod],
    [.Mem, .Qof, .Dalet, .Shin, .Yod, .MemFinal],
    [.Tav, .Pe, .Nun, .He]
  ]
theorem v0_82_pair : verseCount .Hebrew v0_82 = 27 ∧ verseTotal .Hebrew v0_82 = 1929 := ⟨rfl, rfl⟩

/-- Job 5:2 (Pym 26, 2212). -/
def v0_83 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef, .Vav, .Yod, .Lamed],
    [.Yod, .He, .Resh, .Gimel],
    [.Kaf, .Ayin, .Shin],
    [.Vav, .Pe, .Tav, .He],
    [.Tav, .Mem, .Yod, .Tav],
    [.Qof, .Nun, .Alef, .He]
  ]
theorem v0_83_pair : verseCount .Hebrew v0_83 = 26 ∧ verseTotal .Hebrew v0_83 = 2212 := ⟨rfl, rfl⟩

/-- Job 5:3 (Pym 30, 2282). -/
def v0_84 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Yod],
    [.Resh, .Alef, .Yod, .Tav, .Yod],
    [.Alef, .Vav, .Yod, .Lamed],
    [.Mem, .Shin, .Resh, .Yod, .Shin],
    [.Vav, .Alef, .Qof, .Vav, .Bet],
    [.Nun, .Vav, .He, .Vav],
    [.Pe, .Tav, .Alef, .MemFinal]
  ]
theorem v0_84_pair : verseCount .Hebrew v0_84 = 30 ∧ verseTotal .Hebrew v0_84 = 2282 := ⟨rfl, rfl⟩

/-- Job 5:4 (Pym 31, 1668). -/
def v0_85 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Het, .Qof, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Mem, .Yod, .Shin, .Ayin],
    [.Vav, .Yod, .Dalet, .Kaf, .Alef, .Vav],
    [.Bet, .Shin, .Ayin, .Resh],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_85_pair : verseCount .Hebrew v0_85 = 31 ∧ verseTotal .Hebrew v0_85 = 1668 := ⟨rfl, rfl⟩

/-- Job 5:5 (Pym 40, 2291). -/
def v0_86 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Qof, .Tsadi, .Yod, .Resh, .Vav],
    [.Resh, .Ayin, .Bet],
    [.Yod, .Alef, .Kaf, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Mem, .Tsadi, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Het, .He, .Vav],
    [.Vav, .Shin, .Alef, .PeFinal],
    [.Tsadi, .Mem, .Yod, .MemFinal],
    [.Het, .Yod, .Lamed, .MemFinal]
  ]
theorem v0_86_pair : verseCount .Hebrew v0_86 = 40 ∧ verseTotal .Hebrew v0_86 = 2291 := ⟨rfl, rfl⟩

/-- Job 5:6 (Pym 29, 1024). -/
def v0_87 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Alef],
    [.Mem, .Ayin, .Pe, .Resh],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Mem, .Alef, .Dalet, .Mem, .He],
    [.Lamed, .Alef],
    [.Yod, .Tsadi, .Mem, .Het],
    [.Ayin, .Mem, .Lamed]
  ]
theorem v0_87_pair : verseCount .Hebrew v0_87 = 29 ∧ verseTotal .Hebrew v0_87 = 1024 := ⟨rfl, rfl⟩

/-- Job 5:7 (Pym 29, 1135). -/
def v0_88 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Ayin, .Mem, .Lamed],
    [.Yod, .Vav, .Lamed, .Dalet],
    [.Vav, .Bet, .Nun, .Yod],
    [.Resh, .Shin, .PeFinal],
    [.Yod, .Gimel, .Bet, .Yod, .He, .Vav],
    [.Ayin, .Vav, .PeFinal]
  ]
theorem v0_88_pair : verseCount .Hebrew v0_88 = 29 ∧ verseTotal .Hebrew v0_88 = 1135 := ⟨rfl, rfl⟩

/-- Job 5:8 (Pym 32, 1795). -/
def v0_89 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Dalet, .Resh, .Shin],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Alef, .Lamed, .He, .Yod, .MemFinal],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Dalet, .Bet, .Resh, .Tav, .Yod]
  ]
theorem v0_89_pair : verseCount .Hebrew v0_89 = 32 ∧ verseTotal .Hebrew v0_89 = 1795 := ⟨rfl, rfl⟩

/-- Job 5:9 (Pym 30, 2275). -/
def v0_90 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Het, .Qof, .Resh],
    [.Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v0_90_pair : verseCount .Hebrew v0_90 = 30 ∧ verseTotal .Hebrew v0_90 = 2275 := ⟨rfl, rfl⟩

/-- Job 5:10 (Pym 32, 2469). -/
def v0_91 : VerseOf .Hebrew := [
    [.He, .Nun, .Tav, .NunFinal],
    [.Mem, .Tet, .Resh],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Shin, .Lamed, .Het],
    [.Mem, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Het, .Vav, .Tsadi, .Vav, .Tav]
  ]
theorem v0_91_pair : verseCount .Hebrew v0_91 = 32 ∧ verseTotal .Hebrew v0_91 = 2469 := ⟨rfl, rfl⟩

/-- Job 5:11 (Pym 27, 2203). -/
def v0_92 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Vav, .MemFinal],
    [.Shin, .Pe, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Mem, .Resh, .Vav, .MemFinal],
    [.Vav, .Qof, .Dalet, .Resh, .Yod, .MemFinal],
    [.Shin, .Gimel, .Bet, .Vav],
    [.Yod, .Shin, .Ayin]
  ]
theorem v0_92_pair : verseCount .Hebrew v0_92 = 27 ∧ verseTotal .Hebrew v0_92 = 2203 := ⟨rfl, rfl⟩

/-- Job 5:12 (Pym 34, 3104). -/
def v0_93 : VerseOf .Hebrew := [
    [.Mem, .Pe, .Resh],
    [.Mem, .Het, .Shin, .Bet, .Vav, .Tav],
    [.Ayin, .Resh, .Vav, .Mem, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Ayin, .Shin, .Yod, .Nun, .He],
    [.Yod, .Dalet, .Yod, .He, .MemFinal],
    [.Tav, .Vav, .Shin, .Yod, .He]
  ]
theorem v0_93_pair : verseCount .Hebrew v0_93 = 34 ∧ verseTotal .Hebrew v0_93 = 3104 := ⟨rfl, rfl⟩

/-- Job 5:13 (Pym 28, 2000). -/
def v0_94 : VerseOf .Hebrew := [
    [.Lamed, .Kaf, .Dalet],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Bet, .Ayin, .Resh, .Mem, .MemFinal],
    [.Vav, .Ayin, .Tsadi, .Tav],
    [.Nun, .Pe, .Tav, .Lamed, .Yod, .MemFinal],
    [.Nun, .Mem, .He, .Resh, .He]
  ]
theorem v0_94_pair : verseCount .Hebrew v0_94 = 28 ∧ verseTotal .Hebrew v0_94 = 2000 := ⟨rfl, rfl⟩

/-- Job 5:14 (Pym 29, 1927). -/
def v0_95 : VerseOf .Hebrew := [
    [.Yod, .Vav, .Mem, .MemFinal],
    [.Yod, .Pe, .Gimel, .Shin, .Vav],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Kaf, .Lamed, .Yod, .Lamed, .He],
    [.Yod, .Mem, .Shin, .Shin, .Vav],
    [.Bet, .Tsadi, .He, .Resh, .Yod, .MemFinal]
  ]
theorem v0_95_pair : verseCount .Hebrew v0_95 = 29 ∧ verseTotal .Hebrew v0_95 = 1927 := ⟨rfl, rfl⟩

/-- Job 5:15 (Pym 25, 1055). -/
def v0_96 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Ayin],
    [.Mem, .Het, .Resh, .Bet],
    [.Mem, .Pe, .Yod, .He, .MemFinal],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Het, .Zayin, .Qof],
    [.Alef, .Bet, .Yod, .Vav, .NunFinal]
  ]
theorem v0_96_pair : verseCount .Hebrew v0_96 = 25 ∧ verseTotal .Hebrew v0_96 = 1055 := ⟨rfl, rfl⟩

/-- Job 5:16 (Pym 23, 1877). -/
def v0_97 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Dalet, .Lamed],
    [.Tav, .Qof, .Vav, .He],
    [.Vav, .Ayin, .Lamed, .Tav, .He],
    [.Qof, .Pe, .Tsadi, .He],
    [.Pe, .Yod, .He]
  ]
theorem v0_97_pair : verseCount .Hebrew v0_97 = 23 ∧ verseTotal .Hebrew v0_97 = 1877 := ⟨rfl, rfl⟩

/-- Job 5:17 (Pym 35, 2228). -/
def v0_98 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Alef, .Shin, .Resh, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Vav, .Kaf, .Het, .Nun, .Vav],
    [.Alef, .Lamed, .Vav, .He],
    [.Vav, .Mem, .Vav, .Samekh, .Resh],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Lamed],
    [.Tav, .Mem, .Alef, .Samekh]
  ]
theorem v0_98_pair : verseCount .Hebrew v0_98 = 35 ∧ verseTotal .Hebrew v0_98 = 2228 := ⟨rfl, rfl⟩

/-- Job 5:18 (Pym 29, 1330). -/
def v0_99 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Kaf, .Alef, .Yod, .Bet],
    [.Vav, .Yod, .Het, .Bet, .Shin],
    [.Yod, .Mem, .Het, .TsadiFinal],
    [.Vav, .Yod, .Dalet, .Vav],
    [.Tav, .Resh, .Pe, .Yod, .Nun, .He]
  ]
theorem v0_99_pair : verseCount .Hebrew v0_99 = 29 ∧ verseTotal .Hebrew v0_99 = 1330 := ⟨rfl, rfl⟩

/-- Job 5:19 (Pym 26, 2244). -/
def v0_100 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Shin],
    [.Tsadi, .Resh, .Vav, .Tav],
    [.Yod, .Tsadi, .Yod, .Lamed, .KafFinal],
    [.Vav, .Bet, .Shin, .Bet, .Ayin],
    [.Lamed, .Alef],
    [.Yod, .Gimel, .Ayin],
    [.Bet, .KafFinal],
    [.Resh, .Ayin]
  ]
theorem v0_100_pair : verseCount .Hebrew v0_100 = 26 ∧ verseTotal .Hebrew v0_100 = 2244 := ⟨rfl, rfl⟩

/-- Job 5:20 (Pym 25, 1269). -/
def v0_101 : VerseOf .Hebrew := [
    [.Bet, .Resh, .Ayin, .Bet],
    [.Pe, .Dalet, .KafFinal],
    [.Mem, .Mem, .Vav, .Tav],
    [.Vav, .Bet, .Mem, .Lamed, .Het, .Mem, .He],
    [.Mem, .Yod, .Dalet, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_101_pair : verseCount .Hebrew v0_101 = 25 ∧ verseTotal .Hebrew v0_101 = 1269 := ⟨rfl, rfl⟩

/-- Job 5:21 (Pym 28, 2155). -/
def v0_102 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav, .Tet],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Tav, .Het, .Bet, .Alef],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef],
    [.Mem, .Shin, .Dalet],
    [.Kaf, .Yod],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_102_pair : verseCount .Hebrew v0_102 = 28 ∧ verseTotal .Hebrew v0_102 = 2155 := ⟨rfl, rfl⟩

/-- Job 5:22 (Pym 27, 2730). -/
def v0_103 : VerseOf .Hebrew := [
    [.Lamed, .Shin, .Dalet],
    [.Vav, .Lamed, .Kaf, .Pe, .NunFinal],
    [.Tav, .Shin, .Het, .Qof],
    [.Vav, .Mem, .Het, .Yod, .Tav],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Yod, .Resh, .Alef]
  ]
theorem v0_103_pair : verseCount .Hebrew v0_103 = 27 ∧ verseTotal .Hebrew v0_103 = 2730 := ⟨rfl, rfl⟩

/-- Job 5:23 (Pym 32, 2317). -/
def v0_104 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .MemFinal],
    [.Alef, .Bet, .Nun, .Yod],
    [.He, .Shin, .Dalet, .He],
    [.Bet, .Resh, .Yod, .Tav, .KafFinal],
    [.Vav, .Het, .Yod, .Tav],
    [.He, .Shin, .Dalet, .He],
    [.He, .Shin, .Lamed, .Mem, .He],
    [.Lamed, .KafFinal]
  ]
theorem v0_104_pair : verseCount .Hebrew v0_104 = 32 ∧ verseTotal .Hebrew v0_104 = 2317 := ⟨rfl, rfl⟩

/-- Job 5:24 (Pym 30, 2073). -/
def v0_105 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Shin, .Lamed, .Vav, .MemFinal],
    [.Alef, .He, .Lamed, .KafFinal],
    [.Vav, .Pe, .Qof, .Dalet, .Tav],
    [.Nun, .Vav, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Het, .Tet, .Alef]
  ]
theorem v0_105_pair : verseCount .Hebrew v0_105 = 30 ∧ verseTotal .Hebrew v0_105 = 2073 := ⟨rfl, rfl⟩

/-- Job 5:25 (Pym 28, 1925). -/
def v0_106 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Dalet, .Ayin, .Tav],
    [.Kaf, .Yod],
    [.Resh, .Bet],
    [.Zayin, .Resh, .Ayin, .KafFinal],
    [.Vav, .Tsadi, .Alef, .Tsadi, .Alef, .Yod, .KafFinal],
    [.Kaf, .Ayin, .Shin, .Bet],
    [.He, .Alef, .Resh, .TsadiFinal]
  ]
theorem v0_106_pair : verseCount .Hebrew v0_106 = 28 ∧ verseTotal .Hebrew v0_106 = 1925 := ⟨rfl, rfl⟩

/-- Job 5:26 (Pym 27, 2133). -/
def v0_107 : VerseOf .Hebrew := [
    [.Tav, .Bet, .Vav, .Alef],
    [.Bet, .Kaf, .Lamed, .Het],
    [.Alef, .Lamed, .Yod],
    [.Qof, .Bet, .Resh],
    [.Kaf, .Ayin, .Lamed, .Vav, .Tav],
    [.Gimel, .Dalet, .Yod, .Shin],
    [.Bet, .Ayin, .Tav, .Vav]
  ]
theorem v0_107_pair : verseCount .Hebrew v0_107 = 27 ∧ verseTotal .Hebrew v0_107 = 2133 := ⟨rfl, rfl⟩

/-- Job 5:27 (Pym 30, 1924). -/
def v0_108 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Zayin, .Alef, .Tav],
    [.Het, .Qof, .Resh, .Nun, .Vav, .He],
    [.Kaf, .NunFinal],
    [.He, .Yod, .Alef],
    [.Shin, .Mem, .Ayin, .Nun, .He],
    [.Vav, .Alef, .Tav, .He],
    [.Dalet, .Ayin],
    [.Lamed, .KafFinal]
  ]
theorem v0_108_pair : verseCount .Hebrew v0_108 = 30 ∧ verseTotal .Hebrew v0_108 = 1924 := ⟨rfl, rfl⟩

/-- Job 6:1 (Pym 13, 412). -/
def v0_109 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_109_pair : verseCount .Hebrew v0_109 = 13 ∧ verseTotal .Hebrew v0_109 = 412 := ⟨rfl, rfl⟩

/-- Job 6:2 (Pym 33, 2232). -/
def v0_110 : VerseOf .Hebrew := [
    [.Lamed, .Vav],
    [.Shin, .Qof, .Vav, .Lamed],
    [.Yod, .Shin, .Qof, .Lamed],
    [.Kaf, .Ayin, .Shin, .Yod],
    [.Vav, .He, .Yod, .Tav, .Yod],
    [.Bet, .Mem, .Alef, .Zayin, .Nun, .Yod, .MemFinal],
    [.Yod, .Shin, .Alef, .Vav],
    [.Yod, .Het, .Dalet]
  ]
theorem v0_110_pair : verseCount .Hebrew v0_110 = 33 ∧ verseTotal .Hebrew v0_110 = 2232 := ⟨rfl, rfl⟩

/-- Job 6:3 (Pym 28, 1217). -/
def v0_111 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Mem, .Het, .Vav, .Lamed],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Yod, .Kaf, .Bet, .Dalet],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Lamed, .Ayin, .Vav]
  ]
theorem v0_111_pair : verseCount .Hebrew v0_111 = 28 ∧ verseTotal .Hebrew v0_111 = 1217 := ⟨rfl, rfl⟩

/-- Job 6:4 (Pym 42, 3390). -/
def v0_112 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Het, .Tsadi, .Yod],
    [.Shin, .Dalet, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Alef, .Shin, .Resh],
    [.Het, .Mem, .Tav, .MemFinal],
    [.Shin, .Tav, .He],
    [.Resh, .Vav, .Het, .Yod],
    [.Bet, .Ayin, .Vav, .Tav, .Yod],
    [.Alef, .Lamed, .Vav, .He],
    [.Yod, .Ayin, .Resh, .Kaf, .Vav, .Nun, .Yod]
  ]
theorem v0_112_pair : verseCount .Hebrew v0_112 = 42 ∧ verseTotal .Hebrew v0_112 = 3390 := ⟨rfl, rfl⟩

/-- Job 6:5 (Pym 30, 1679). -/
def v0_113 : VerseOf .Hebrew := [
    [.He, .Yod, .Nun, .He, .Qof],
    [.Pe, .Resh, .Alef],
    [.Ayin, .Lamed, .Yod],
    [.Dalet, .Shin, .Alef],
    [.Alef, .MemFinal],
    [.Yod, .Gimel, .Ayin, .He],
    [.Shin, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Bet, .Lamed, .Yod, .Lamed, .Vav]
  ]
theorem v0_113_pair : verseCount .Hebrew v0_113 = 30 ∧ verseTotal .Hebrew v0_113 = 1679 := ⟨rfl, rfl⟩

/-- Job 6:6 (Pym 31, 2102). -/
def v0_114 : VerseOf .Hebrew := [
    [.He, .Yod, .Alef, .Kaf, .Lamed],
    [.Tav, .Pe, .Lamed],
    [.Mem, .Bet, .Lamed, .Yod],
    [.Mem, .Lamed, .Het],
    [.Alef, .MemFinal],
    [.Yod, .Shin],
    [.Tet, .Ayin, .MemFinal],
    [.Bet, .Resh, .Yod, .Resh],
    [.Het, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_114_pair : verseCount .Hebrew v0_114 = 31 ∧ verseTotal .Hebrew v0_114 = 2102 := ⟨rfl, rfl⟩

/-- Job 6:7 (Pym 24, 873). -/
def v0_115 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Nun, .He],
    [.Lamed, .Nun, .Gimel, .Vav, .Ayin],
    [.Nun, .Pe, .Shin, .Yod],
    [.He, .Mem, .He],
    [.Kaf, .Dalet, .Vav, .Yod],
    [.Lamed, .Het, .Mem, .Yod]
  ]
theorem v0_115_pair : verseCount .Hebrew v0_115 = 24 ∧ verseTotal .Hebrew v0_115 = 873 := ⟨rfl, rfl⟩

/-- Job 6:8 (Pym 27, 3084). -/
def v0_116 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Tav, .Bet, .Vav, .Alef],
    [.Shin, .Alef, .Lamed, .Tav, .Yod],
    [.Vav, .Tav, .Qof, .Vav, .Tav, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Lamed, .Vav, .He]
  ]
theorem v0_116_pair : verseCount .Hebrew v0_116 = 27 ∧ verseTotal .Hebrew v0_116 = 3084 := ⟨rfl, rfl⟩

/-- Job 6:9 (Pym 28, 1058). -/
def v0_117 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Vav, .Yod, .Dalet, .Kaf, .Alef, .Nun, .Yod],
    [.Yod, .Tav, .Resh],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Yod, .Bet, .Tsadi, .Ayin, .Nun, .Yod]
  ]
theorem v0_117_pair : verseCount .Hebrew v0_117 = 28 ∧ verseTotal .Hebrew v0_117 = 1058 := ⟨rfl, rfl⟩

/-- Job 6:10 (Pym 47, 2459). -/
def v0_118 : VerseOf .Hebrew := [
    [.Vav, .Tav, .He, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Nun, .Het, .Mem, .Tav, .Yod],
    [.Vav, .Alef, .Samekh, .Lamed, .Dalet, .He],
    [.Bet, .Het, .Yod, .Lamed, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Mem, .Vav, .Lamed],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .Het, .Dalet, .Tav, .Yod],
    [.Alef, .Mem, .Resh, .Yod],
    [.Qof, .Dalet, .Vav, .Shin]
  ]
theorem v0_118_pair : verseCount .Hebrew v0_118 = 47 ∧ verseTotal .Hebrew v0_118 = 2459 := ⟨rfl, rfl⟩

/-- Job 6:11 (Pym 28, 1115). -/
def v0_119 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Kaf, .Het, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Yod, .Het, .Lamed],
    [.Vav, .Mem, .He],
    [.Qof, .Tsadi, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Alef, .Resh, .Yod, .KafFinal],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_119_pair : verseCount .Hebrew v0_119 = 28 ∧ verseTotal .Hebrew v0_119 = 1115 := ⟨rfl, rfl⟩

/-- Job 6:12 (Pym 22, 1127). -/
def v0_120 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Kaf, .Het],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Kaf, .Het, .Yod],
    [.Alef, .MemFinal],
    [.Bet, .Shin, .Resh, .Yod],
    [.Nun, .Het, .Vav, .Shin]
  ]
theorem v0_120_pair : verseCount .Hebrew v0_120 = 22 ∧ verseTotal .Hebrew v0_120 = 1127 := ⟨rfl, rfl⟩

/-- Job 6:13 (Pym 26, 1734). -/
def v0_121 : VerseOf .Hebrew := [
    [.He, .Alef, .MemFinal],
    [.Alef, .Yod, .NunFinal],
    [.Ayin, .Zayin, .Resh, .Tav, .Yod],
    [.Bet, .Yod],
    [.Vav, .Tav, .Shin, .Yod, .He],
    [.Nun, .Dalet, .Het, .He],
    [.Mem, .Mem, .Nun, .Yod]
  ]
theorem v0_121_pair : verseCount .Hebrew v0_121 = 26 ∧ verseTotal .Hebrew v0_121 = 1734 := ⟨rfl, rfl⟩

/-- Job 6:14 (Pym 24, 1549). -/
def v0_122 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .Samekh],
    [.Mem, .Resh, .Ayin, .He, .Vav],
    [.Het, .Samekh, .Dalet],
    [.Vav, .Yod, .Resh, .Alef, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Ayin, .Zayin, .Vav, .Bet]
  ]
theorem v0_122_pair : verseCount .Hebrew v0_122 = 24 ∧ verseTotal .Hebrew v0_122 = 1549 := ⟨rfl, rfl⟩

/-- Job 6:15 (Pym 28, 825). -/
def v0_123 : VerseOf .Hebrew := [
    [.Alef, .Het, .Yod],
    [.Bet, .Gimel, .Dalet, .Vav],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Het, .Lamed],
    [.Kaf, .Alef, .Pe, .Yod, .Qof],
    [.Nun, .Het, .Lamed, .Yod, .MemFinal],
    [.Yod, .Ayin, .Bet, .Resh, .Vav]
  ]
theorem v0_123_pair : verseCount .Hebrew v0_123 = 28 ∧ verseTotal .Hebrew v0_123 = 825 := ⟨rfl, rfl⟩

/-- Job 6:16 (Pym 25, 1806). -/
def v0_124 : VerseOf .Hebrew := [
    [.He, .Qof, .Dalet, .Resh, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Qof, .Resh, .Het],
    [.Ayin, .Lamed, .Yod, .Mem, .Vav],
    [.Yod, .Tav, .Ayin, .Lamed, .MemFinal],
    [.Shin, .Lamed, .Gimel]
  ]
theorem v0_124_pair : verseCount .Hebrew v0_124 = 25 ∧ verseTotal .Hebrew v0_124 = 1806 := ⟨rfl, rfl⟩

/-- Job 6:17 (Pym 28, 1755). -/
def v0_125 : VerseOf .Hebrew := [
    [.Bet, .Ayin, .Tav],
    [.Yod, .Zayin, .Resh, .Bet, .Vav],
    [.Nun, .Tsadi, .Mem, .Tav, .Vav],
    [.Bet, .Het, .Mem, .Vav],
    [.Nun, .Dalet, .Ayin, .Kaf, .Vav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .MemFinal]
  ]
theorem v0_125_pair : verseCount .Hebrew v0_125 = 28 ∧ verseTotal .Hebrew v0_125 = 1755 := ⟨rfl, rfl⟩

/-- Job 6:18 (Pym 28, 1963). -/
def v0_126 : VerseOf .Hebrew := [
    [.Yod, .Lamed, .Pe, .Tav, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Dalet, .Resh, .Kaf, .MemFinal],
    [.Yod, .Ayin, .Lamed, .Vav],
    [.Bet, .Tav, .He, .Vav],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .Vav]
  ]
theorem v0_126_pair : verseCount .Hebrew v0_126 = 28 ∧ verseTotal .Hebrew v0_126 = 1963 := ⟨rfl, rfl⟩

/-- Job 6:19 (Pym 27, 2044). -/
def v0_127 : VerseOf .Hebrew := [
    [.He, .Bet, .Yod, .Tet, .Vav],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Tav, .Mem, .Alef],
    [.He, .Lamed, .Yod, .Kaf, .Tav],
    [.Shin, .Bet, .Alef],
    [.Qof, .Vav, .Vav],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_127_pair : verseCount .Hebrew v0_127 = 27 ∧ verseTotal .Hebrew v0_127 = 2044 := ⟨rfl, rfl⟩

/-- Job 6:20 (Pym 21, 765). -/
def v0_128 : VerseOf .Hebrew := [
    [.Bet, .Shin, .Vav],
    [.Kaf, .Yod],
    [.Bet, .Tet, .Het],
    [.Bet, .Alef, .Vav],
    [.Ayin, .Dalet, .Yod, .He],
    [.Vav, .Yod, .Het, .Pe, .Resh, .Vav]
  ]
theorem v0_128_pair : verseCount .Hebrew v0_128 = 21 ∧ verseTotal .Hebrew v0_128 = 765 := ⟨rfl, rfl⟩

/-- Job 6:21 (Pym 25, 3039). -/
def v0_129 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.He, .Yod, .Yod, .Tav, .MemFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Vav],
    [.Het, .Tav, .Tav],
    [.Vav, .Tav, .Yod, .Resh, .Alef, .Vav]
  ]
theorem v0_129_pair : verseCount .Hebrew v0_129 = 25 ∧ verseTotal .Hebrew v0_129 = 3039 := ⟨rfl, rfl⟩

/-- Job 6:22 (Pym 27, 1277). -/
def v0_130 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.He, .Bet, .Vav],
    [.Lamed, .Yod],
    [.Vav, .Mem, .Kaf, .Het, .Kaf, .MemFinal],
    [.Shin, .Het, .Dalet, .Vav],
    [.Bet, .Ayin, .Dalet, .Yod]
  ]
theorem v0_130_pair : verseCount .Hebrew v0_130 = 27 ∧ verseTotal .Hebrew v0_130 = 1277 := ⟨rfl, rfl⟩

/-- Job 6:23 (Pym 28, 1525). -/
def v0_131 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Lamed, .Tet, .Vav, .Nun, .Yod],
    [.Mem, .Yod, .Dalet],
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Yod, .Dalet],
    [.Ayin, .Resh, .Yod, .Tsadi, .Yod, .MemFinal],
    [.Tav, .Pe, .Dalet, .Vav, .Nun, .Yod]
  ]
theorem v0_131_pair : verseCount .Hebrew v0_131 = 28 ∧ verseTotal .Hebrew v0_131 = 1525 := ⟨rfl, rfl⟩

/-- Job 6:24 (Pym 30, 1750). -/
def v0_132 : VerseOf .Hebrew := [
    [.He, .Vav, .Resh, .Vav, .Nun, .Yod],
    [.Vav, .Alef, .Nun, .Yod],
    [.Alef, .Het, .Resh, .Yod, .Shin],
    [.Vav, .Mem, .He],
    [.Shin, .Gimel, .Yod, .Tav, .Yod],
    [.He, .Bet, .Yod, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_132_pair : verseCount .Hebrew v0_132 = 30 ∧ verseTotal .Hebrew v0_132 = 1750 := ⟨rfl, rfl⟩

/-- Job 6:25 (Pym 29, 1436). -/
def v0_133 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Nun, .Mem, .Resh, .Tsadi, .Vav],
    [.Alef, .Mem, .Resh, .Yod],
    [.Yod, .Shin, .Resh],
    [.Vav, .Mem, .He],
    [.Yod, .Vav, .Kaf, .Yod, .Het],
    [.He, .Vav, .Kaf, .Het],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v0_133_pair : verseCount .Hebrew v0_133 = 29 ∧ verseTotal .Hebrew v0_133 = 1436 := ⟨rfl, rfl⟩

/-- Job 6:26 (Pym 27, 1762). -/
def v0_134 : VerseOf .Hebrew := [
    [.He, .Lamed, .He, .Vav, .Kaf, .Het],
    [.Mem, .Lamed, .Yod, .MemFinal],
    [.Tav, .Het, .Shin, .Bet, .Vav],
    [.Vav, .Lamed, .Resh, .Vav, .Het],
    [.Alef, .Mem, .Resh, .Yod],
    [.Nun, .Alef, .Shin]
  ]
theorem v0_134_pair : verseCount .Hebrew v0_134 = 27 ∧ verseTotal .Hebrew v0_134 = 1762 := ⟨rfl, rfl⟩

/-- Job 6:27 (Pym 25, 2235). -/
def v0_135 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Ayin, .Lamed],
    [.Yod, .Tav, .Vav, .MemFinal],
    [.Tav, .Pe, .Yod, .Lamed, .Vav],
    [.Vav, .Tav, .Kaf, .Resh, .Vav],
    [.Ayin, .Lamed],
    [.Resh, .Yod, .Ayin, .Kaf, .MemFinal]
  ]
theorem v0_135_pair : verseCount .Hebrew v0_135 = 25 ∧ verseTotal .Hebrew v0_135 = 2235 := ⟨rfl, rfl⟩

/-- Job 6:28 (Pym 29, 1064). -/
def v0_136 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Tav, .He],
    [.He, .Vav, .Alef, .Yod, .Lamed, .Vav],
    [.Pe, .Nun, .Vav],
    [.Bet, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Pe, .Nun, .Yod, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Alef, .Kaf, .Zayin, .Bet]
  ]
theorem v0_136_pair : verseCount .Hebrew v0_136 = 29 ∧ verseTotal .Hebrew v0_136 = 1064 := ⟨rfl, rfl⟩

/-- Job 6:29 (Pym 27, 1525). -/
def v0_137 : VerseOf .Hebrew := [
    [.Shin, .Bet, .Vav],
    [.Nun, .Alef],
    [.Alef, .Lamed],
    [.Tav, .He, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Shin, .Bet, .Yod],
    [.Ayin, .Vav, .Dalet],
    [.Tsadi, .Dalet, .Qof, .Yod],
    [.Bet, .He]
  ]
theorem v0_137_pair : verseCount .Hebrew v0_137 = 27 ∧ verseTotal .Hebrew v0_137 = 1525 := ⟨rfl, rfl⟩

/-- Job 6:30 (Pym 28, 1423). -/
def v0_138 : VerseOf .Hebrew := [
    [.He, .Yod, .Shin],
    [.Bet, .Lamed, .Shin, .Vav, .Nun, .Yod],
    [.Ayin, .Vav, .Lamed, .He],
    [.Alef, .MemFinal],
    [.Het, .Kaf, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.He, .Vav, .Vav, .Tav]
  ]
theorem v0_138_pair : verseCount .Hebrew v0_138 = 28 ∧ verseTotal .Hebrew v0_138 = 1423 := ⟨rfl, rfl⟩

/-- Job 7:1 (Pym 29, 1589). -/
def v0_139 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Tsadi, .Bet, .Alef],
    [.Lamed, .Alef, .Nun, .Vav, .Shin],
    [.Ayin, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Kaf, .Yod, .Mem, .Yod],
    [.Shin, .Kaf, .Yod, .Resh],
    [.Yod, .Mem, .Yod, .Vav]
  ]
theorem v0_139_pair : verseCount .Hebrew v0_139 = 29 ∧ verseTotal .Hebrew v0_139 = 1589 := ⟨rfl, rfl⟩

/-- Job 7:2 (Pym 24, 1470). -/
def v0_140 : VerseOf .Hebrew := [
    [.Kaf, .Ayin, .Bet, .Dalet],
    [.Yod, .Shin, .Alef, .PeFinal],
    [.Tsadi, .Lamed],
    [.Vav, .Kaf, .Shin, .Kaf, .Yod, .Resh],
    [.Yod, .Qof, .Vav, .He],
    [.Pe, .Ayin, .Lamed, .Vav]
  ]
theorem v0_140_pair : verseCount .Hebrew v0_140 = 24 ∧ verseTotal .Hebrew v0_140 = 1470 := ⟨rfl, rfl⟩

/-- Job 7:3 (Pym 31, 1906). -/
def v0_141 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.He, .Nun, .Het, .Lamed, .Tav, .Yod],
    [.Lamed, .Yod],
    [.Yod, .Resh, .Het, .Yod],
    [.Shin, .Vav, .Alef],
    [.Vav, .Lamed, .Yod, .Lamed, .Vav, .Tav],
    [.Ayin, .Mem, .Lamed],
    [.Mem, .Nun, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_141_pair : verseCount .Hebrew v0_141 = 31 ∧ verseTotal .Hebrew v0_141 = 1906 := ⟨rfl, rfl⟩

/-- Job 7:4 (Pym 44, 3763). -/
def v0_142 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Kaf, .Bet, .Tav, .Yod],
    [.Vav, .Alef, .Mem, .Resh, .Tav, .Yod],
    [.Mem, .Tav, .Yod],
    [.Alef, .Qof, .Vav, .MemFinal],
    [.Vav, .Mem, .Dalet, .Dalet],
    [.Ayin, .Resh, .Bet],
    [.Vav, .Shin, .Bet, .Ayin, .Tav, .Yod],
    [.Nun, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Nun, .Shin, .PeFinal]
  ]
theorem v0_142_pair : verseCount .Hebrew v0_142 = 44 ∧ verseTotal .Hebrew v0_142 = 3763 := ⟨rfl, rfl⟩

/-- Job 7:5 (Pym 29, 2434). -/
def v0_143 : VerseOf .Hebrew := [
    [.Lamed, .Bet, .Shin],
    [.Bet, .Shin, .Resh, .Yod],
    [.Resh, .Mem, .He],
    [.Vav, .Gimel, .Yod, .Shin],
    [.Ayin, .Pe, .Resh],
    [.Ayin, .Vav, .Resh, .Yod],
    [.Resh, .Gimel, .Ayin],
    [.Vav, .Yod, .Mem, .Alef, .Samekh]
  ]
theorem v0_143_pair : verseCount .Hebrew v0_143 = 29 ∧ verseTotal .Hebrew v0_143 = 2434 := ⟨rfl, rfl⟩

/-- Job 7:6 (Pym 25, 1226). -/
def v0_144 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Yod],
    [.Qof, .Lamed, .Vav],
    [.Mem, .Nun, .Yod],
    [.Alef, .Resh, .Gimel],
    [.Vav, .Yod, .Kaf, .Lamed, .Vav],
    [.Bet, .Alef, .Pe, .Samekh],
    [.Tav, .Qof, .Vav, .He]
  ]
theorem v0_144_pair : verseCount .Hebrew v0_144 = 25 ∧ verseTotal .Hebrew v0_144 = 1226 := ⟨rfl, rfl⟩

/-- Job 7:7 (Pym 29, 2032). -/
def v0_145 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Kaf, .Yod],
    [.Resh, .Vav, .Het],
    [.Het, .Yod, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Bet],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Lamed, .Resh, .Alef, .Vav, .Tav],
    [.Tet, .Vav, .Bet]
  ]
theorem v0_145_pair : verseCount .Hebrew v0_145 = 29 ∧ verseTotal .Hebrew v0_145 = 2032 := ⟨rfl, rfl⟩

/-- Job 7:8 (Pym 27, 1637). -/
def v0_146 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Tav, .Shin, .Vav, .Resh, .Nun, .Yod],
    [.Ayin, .Yod, .NunFinal],
    [.Resh, .Alef, .Yod],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal],
    [.Bet, .Yod],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Yod]
  ]
theorem v0_146_pair : verseCount .Hebrew v0_146 = 27 ∧ verseTotal .Hebrew v0_146 = 1637 := ⟨rfl, rfl⟩

/-- Job 7:9 (Pym 26, 1064). -/
def v0_147 : VerseOf .Hebrew := [
    [.Kaf, .Lamed, .He],
    [.Ayin, .Nun, .NunFinal],
    [.Vav, .Yod, .Lamed, .KafFinal],
    [.Kaf, .NunFinal],
    [.Yod, .Vav, .Resh, .Dalet],
    [.Shin, .Alef, .Vav, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Lamed, .He]
  ]
theorem v0_147_pair : verseCount .Hebrew v0_147 = 26 ∧ verseTotal .Hebrew v0_147 = 1064 := ⟨rfl, rfl⟩

/-- Job 7:10 (Pym 30, 1476). -/
def v0_148 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin, .Vav, .Bet],
    [.Ayin, .Vav, .Dalet],
    [.Lamed, .Bet, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Kaf, .Yod, .Resh, .Nun, .Vav],
    [.Ayin, .Vav, .Dalet],
    [.Mem, .Qof, .Mem, .Vav]
  ]
theorem v0_148_pair : verseCount .Hebrew v0_148 = 30 ∧ verseTotal .Hebrew v0_148 = 1476 := ⟨rfl, rfl⟩

/-- Job 7:11 (Pym 37, 2288). -/
def v0_149 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Het, .Shin, .KafFinal],
    [.Pe, .Yod],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Bet, .Tsadi, .Resh],
    [.Resh, .Vav, .Het, .Yod],
    [.Alef, .Shin, .Yod, .Het, .He],
    [.Bet, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_149_pair : verseCount .Hebrew v0_149 = 37 ∧ verseTotal .Hebrew v0_149 = 2288 := ⟨rfl, rfl⟩

/-- Job 7:12 (Pym 25, 2137). -/
def v0_150 : VerseOf .Hebrew := [
    [.He, .Yod, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .MemFinal],
    [.Tav, .Nun, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Tav, .Shin, .Yod, .MemFinal],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Shin, .Mem, .Resh]
  ]
theorem v0_150_pair : verseCount .Hebrew v0_150 = 25 ∧ verseTotal .Hebrew v0_150 = 2137 := ⟨rfl, rfl⟩

/-- Job 7:13 (Pym 30, 2832). -/
def v0_151 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Tav, .Nun, .Het, .Mem, .Nun, .Yod],
    [.Ayin, .Resh, .Shin, .Yod],
    [.Yod, .Shin, .Alef],
    [.Bet, .Shin, .Yod, .Het, .Yod],
    [.Mem, .Shin, .Kaf, .Bet, .Yod]
  ]
theorem v0_151_pair : verseCount .Hebrew v0_151 = 30 ∧ verseTotal .Hebrew v0_151 = 2832 := ⟨rfl, rfl⟩

/-- Job 7:14 (Pym 26, 2819). -/
def v0_152 : VerseOf .Hebrew := [
    [.Vav, .Het, .Tav, .Tav, .Nun, .Yod],
    [.Bet, .Het, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Mem, .Het, .Zayin, .Yod, .Nun, .Vav, .Tav],
    [.Tav, .Bet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v0_152_pair : verseCount .Hebrew v0_152 = 26 ∧ verseTotal .Hebrew v0_152 = 2819 := ⟨rfl, rfl⟩

/-- Job 7:15 (Pym 23, 2356). -/
def v0_153 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Bet, .Het, .Resh],
    [.Mem, .Het, .Nun, .Qof],
    [.Nun, .Pe, .Shin, .Yod],
    [.Mem, .Vav, .Tav],
    [.Mem, .Ayin, .Tsadi, .Mem, .Vav, .Tav, .Yod]
  ]
theorem v0_153_pair : verseCount .Hebrew v0_153 = 23 ∧ verseTotal .Hebrew v0_153 = 2356 := ⟨rfl, rfl⟩

/-- Job 7:16 (Pym 30, 1045). -/
def v0_154 : VerseOf .Hebrew := [
    [.Mem, .Alef, .Samekh, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Ayin, .Lamed, .MemFinal],
    [.Alef, .Het, .Yod, .He],
    [.Het, .Dalet, .Lamed],
    [.Mem, .Mem, .Nun, .Yod],
    [.Kaf, .Yod],
    [.He, .Bet, .Lamed],
    [.Yod, .Mem, .Yod]
  ]
theorem v0_154_pair : verseCount .Hebrew v0_154 = 30 ∧ verseTotal .Hebrew v0_154 = 1045 := ⟨rfl, rfl⟩

/-- Job 7:17 (Pym 28, 2170). -/
def v0_155 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Tav, .Gimel, .Dalet, .Lamed, .Nun, .Vav],
    [.Vav, .Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Lamed, .Bet, .KafFinal]
  ]
theorem v0_155_pair : verseCount .Hebrew v0_155 = 28 ∧ verseTotal .Hebrew v0_155 = 2170 := ⟨rfl, rfl⟩

/-- Job 7:18 (Pym 25, 1897). -/
def v0_156 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Pe, .Qof, .Dalet, .Nun, .Vav],
    [.Lamed, .Bet, .Qof, .Resh, .Yod, .MemFinal],
    [.Lamed, .Resh, .Gimel, .Ayin, .Yod, .MemFinal],
    [.Tav, .Bet, .Het, .Nun, .Nun, .Vav]
  ]
theorem v0_156_pair : verseCount .Hebrew v0_156 = 25 ∧ verseTotal .Hebrew v0_156 = 1897 := ⟨rfl, rfl⟩

/-- Job 7:19 (Pym 29, 2278). -/
def v0_157 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Ayin, .He],
    [.Mem, .Mem, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Pe, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Ayin, .Yod],
    [.Resh, .Qof, .Yod]
  ]
theorem v0_157_pair : verseCount .Hebrew v0_157 = 29 ∧ verseTotal .Hebrew v0_157 = 2278 := ⟨rfl, rfl⟩

/-- Job 7:20 (Pym 47, 2750). -/
def v0_158 : VerseOf .Hebrew := [
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Mem, .He],
    [.Alef, .Pe, .Ayin, .Lamed],
    [.Lamed, .KafFinal],
    [.Nun, .Tsadi, .Resh],
    [.He, .Alef, .Dalet, .MemFinal],
    [.Lamed, .Mem, .He],
    [.Shin, .Mem, .Tav, .Nun, .Yod],
    [.Lamed, .Mem, .Pe, .Gimel, .Ayin],
    [.Lamed, .KafFinal],
    [.Vav, .Alef, .He, .Yod, .He],
    [.Ayin, .Lamed, .Yod],
    [.Lamed, .Mem, .Shin, .Alef]
  ]
theorem v0_158_pair : verseCount .Hebrew v0_158 = 47 ∧ verseTotal .Hebrew v0_158 = 2750 := ⟨rfl, rfl⟩

/-- Job 7:21 (Pym 50, 4777). -/
def v0_159 : VerseOf .Hebrew := [
    [.Vav, .Mem, .He],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Alef],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Vav, .Tav, .Ayin, .Bet, .Yod, .Resh],
    [.Alef, .Tav],
    [.Ayin, .Vav, .Nun, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Lamed, .Ayin, .Pe, .Resh],
    [.Alef, .Shin, .Kaf, .Bet],
    [.Vav, .Shin, .Het, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Yod, .Nun, .Nun, .Yod]
  ]
theorem v0_159_pair : verseCount .Hebrew v0_159 = 50 ∧ verseTotal .Hebrew v0_159 = 4777 := ⟨rfl, rfl⟩

/-- Job 8:1 (Pym 18, 762). -/
def v0_160 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Bet, .Lamed, .Dalet, .Dalet],
    [.He, .Shin, .Vav, .Het, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_160_pair : verseCount .Hebrew v0_160 = 18 ∧ verseTotal .Hebrew v0_160 = 762 := ⟨rfl, rfl⟩

/-- Job 8:2 (Pym 26, 1474). -/
def v0_161 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Alef, .NunFinal],
    [.Tav, .Mem, .Lamed, .Lamed],
    [.Alef, .Lamed, .He],
    [.Vav, .Resh, .Vav, .Het],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Alef, .Mem, .Resh, .Yod],
    [.Pe, .Yod, .KafFinal]
  ]
theorem v0_161_pair : verseCount .Hebrew v0_161 = 26 ∧ verseTotal .Hebrew v0_161 = 1474 := ⟨rfl, rfl⟩

/-- Job 8:3 (Pym 24, 1992). -/
def v0_162 : VerseOf .Hebrew := [
    [.He, .Alef, .Lamed],
    [.Yod, .Ayin, .Vav, .Tav],
    [.Mem, .Shin, .Pe, .Tet],
    [.Vav, .Alef, .MemFinal],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Ayin, .Vav, .Tav],
    [.Tsadi, .Dalet, .Qof]
  ]
theorem v0_162_pair : verseCount .Hebrew v0_162 = 24 ∧ verseTotal .Hebrew v0_162 = 1992 := ⟨rfl, rfl⟩

/-- Job 8:4 (Pym 25, 1083). -/
def v0_163 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Bet, .Nun, .Yod, .KafFinal],
    [.Het, .Tet, .Alef, .Vav],
    [.Lamed, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Bet, .Yod, .Dalet],
    [.Pe, .Shin, .Ayin, .MemFinal]
  ]
theorem v0_163_pair : verseCount .Hebrew v0_163 = 25 ∧ verseTotal .Hebrew v0_163 = 1083 := ⟨rfl, rfl⟩

/-- Job 8:5 (Pym 24, 2676). -/
def v0_164 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Shin, .Het, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Tav, .Het, .Nun, .NunFinal]
  ]
theorem v0_164_pair : verseCount .Hebrew v0_164 = 24 ∧ verseTotal .Hebrew v0_164 = 2676 := ⟨rfl, rfl⟩

/-- Job 8:6 (Pym 35, 2961). -/
def v0_165 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Zayin, .KafFinal],
    [.Vav, .Yod, .Shin, .Resh],
    [.Alef, .Tav, .He],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Yod, .Ayin, .Yod, .Resh],
    [.Ayin, .Lamed, .Yod, .KafFinal],
    [.Vav, .Shin, .Lamed, .MemFinal],
    [.Nun, .Vav, .Tav],
    [.Tsadi, .Dalet, .Qof, .KafFinal]
  ]
theorem v0_165_pair : verseCount .Hebrew v0_165 = 35 ∧ verseTotal .Hebrew v0_165 = 2961 := ⟨rfl, rfl⟩

/-- Job 8:7 (Pym 28, 2365). -/
def v0_166 : VerseOf .Hebrew := [
    [.Vav, .He, .Yod, .He],
    [.Resh, .Alef, .Shin, .Yod, .Tav, .KafFinal],
    [.Mem, .Tsadi, .Ayin, .Resh],
    [.Vav, .Alef, .Het, .Resh, .Yod, .Tav, .KafFinal],
    [.Yod, .Shin, .Gimel, .He],
    [.Mem, .Alef, .Dalet]
  ]
theorem v0_166_pair : verseCount .Hebrew v0_166 = 28 ∧ verseTotal .Hebrew v0_166 = 2365 := ⟨rfl, rfl⟩

/-- Job 8:8 (Pym 29, 2131). -/
def v0_167 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Lamed, .Dalet, .Resh],
    [.Resh, .Yod, .Shin, .Vav, .NunFinal],
    [.Vav, .Kaf, .Vav, .Nun, .NunFinal],
    [.Lamed, .Het, .Qof, .Resh],
    [.Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_167_pair : verseCount .Hebrew v0_167 = 29 ∧ verseTotal .Hebrew v0_167 = 2131 := ⟨rfl, rfl⟩

/-- Job 8:9 (Pym 32, 1449). -/
def v0_168 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Mem, .Vav, .Lamed],
    [.Alef, .Nun, .Het, .Nun, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Tsadi, .Lamed],
    [.Yod, .Mem, .Yod, .Nun, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_168_pair : verseCount .Hebrew v0_168 = 32 ∧ verseTotal .Hebrew v0_168 = 1449 := ⟨rfl, rfl⟩

/-- Job 8:10 (Pym 31, 981). -/
def v0_169 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.He, .MemFinal],
    [.Yod, .Vav, .Resh, .Vav, .KafFinal],
    [.Yod, .Alef, .Mem, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Vav, .Mem, .Lamed, .Bet, .MemFinal],
    [.Yod, .Vav, .Tsadi, .Alef, .Vav],
    [.Mem, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_169_pair : verseCount .Hebrew v0_169 = 31 ∧ verseTotal .Hebrew v0_169 = 981 := ⟨rfl, rfl⟩

/-- Job 8:11 (Pym 27, 663). -/
def v0_170 : VerseOf .Hebrew := [
    [.He, .Yod, .Gimel, .Alef, .He],
    [.Gimel, .Mem, .Alef],
    [.Bet, .Lamed, .Alef],
    [.Bet, .Tsadi, .He],
    [.Yod, .Shin, .Gimel, .He],
    [.Alef, .Het, .Vav],
    [.Bet, .Lamed, .Yod],
    [.Mem, .Yod, .MemFinal]
  ]
theorem v0_170_pair : verseCount .Hebrew v0_170 = 27 ∧ verseTotal .Hebrew v0_170 = 663 := ⟨rfl, rfl⟩

/-- Job 8:12 (Pym 29, 1227). -/
def v0_171 : VerseOf .Hebrew := [
    [.Ayin, .Dalet, .Nun, .Vav],
    [.Bet, .Alef, .Bet, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Tet, .PeFinal],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Kaf, .Lamed],
    [.Het, .Tsadi, .Yod, .Resh],
    [.Yod, .Yod, .Bet, .Shin]
  ]
theorem v0_171_pair : verseCount .Hebrew v0_171 = 29 ∧ verseTotal .Hebrew v0_171 = 1227 := ⟨rfl, rfl⟩

/-- Job 8:13 (Pym 27, 2561). -/
def v0_172 : VerseOf .Hebrew := [
    [.Kaf, .NunFinal],
    [.Alef, .Resh, .Het, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Shin, .Kaf, .Het, .Yod],
    [.Alef, .Lamed],
    [.Vav, .Tav, .Qof, .Vav, .Tav],
    [.Het, .Nun, .PeFinal],
    [.Tav, .Alef, .Bet, .Dalet]
  ]
theorem v0_172_pair : verseCount .Hebrew v0_172 = 27 ∧ verseTotal .Hebrew v0_172 = 2561 := ⟨rfl, rfl⟩

/-- Job 8:14 (Pym 25, 1627). -/
def v0_173 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Yod, .Qof, .Vav, .Tet],
    [.Kaf, .Samekh, .Lamed, .Vav],
    [.Vav, .Bet, .Yod, .Tav],
    [.Ayin, .Kaf, .Bet, .Yod, .Shin],
    [.Mem, .Bet, .Tet, .Het, .Vav]
  ]
theorem v0_173_pair : verseCount .Hebrew v0_173 = 25 ∧ verseTotal .Hebrew v0_173 = 1627 := ⟨rfl, rfl⟩

/-- Job 8:15 (Pym 31, 1445). -/
def v0_174 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Ayin, .NunFinal],
    [.Ayin, .Lamed],
    [.Bet, .Yod, .Tav, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Dalet],
    [.Yod, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal]
  ]
theorem v0_174_pair : verseCount .Hebrew v0_174 = 31 ∧ verseTotal .Hebrew v0_174 = 1445 := ⟨rfl, rfl⟩

/-- Job 8:16 (Pym 28, 2655). -/
def v0_175 : VerseOf .Hebrew := [
    [.Resh, .Tet, .Bet],
    [.He, .Vav, .Alef],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Shin, .Mem, .Shin],
    [.Vav, .Ayin, .Lamed],
    [.Gimel, .Nun, .Tav, .Vav],
    [.Yod, .Nun, .Qof, .Tav, .Vav],
    [.Tav, .Tsadi, .Alef]
  ]
theorem v0_175_pair : verseCount .Hebrew v0_175 = 28 ∧ verseTotal .Hebrew v0_175 = 2655 := ⟨rfl, rfl⟩

/-- Job 8:17 (Pym 26, 1592). -/
def v0_176 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Gimel, .Lamed],
    [.Shin, .Resh, .Shin, .Yod, .Vav],
    [.Yod, .Samekh, .Bet, .Kaf, .Vav],
    [.Bet, .Yod, .Tav],
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Yod, .Het, .Zayin, .He]
  ]
theorem v0_176_pair : verseCount .Hebrew v0_176 = 26 ∧ verseTotal .Hebrew v0_176 = 1592 := ⟨rfl, rfl⟩

/-- Job 8:18 (Pym 28, 1455). -/
def v0_177 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Bet, .Lamed, .Ayin, .Nun, .Vav],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .Vav],
    [.Vav, .Kaf, .Het, .Shin],
    [.Bet, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Yod, .Tav, .Yod, .KafFinal]
  ]
theorem v0_177_pair : verseCount .Hebrew v0_177 = 28 ∧ verseTotal .Hebrew v0_177 = 1455 := ⟨rfl, rfl⟩

/-- Job 8:19 (Pym 26, 1702). -/
def v0_178 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.He, .Vav, .Alef],
    [.Mem, .Shin, .Vav, .Shin],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Mem, .Ayin, .Pe, .Resh],
    [.Alef, .Het, .Resh],
    [.Yod, .Tsadi, .Mem, .Het, .Vav]
  ]
theorem v0_178_pair : verseCount .Hebrew v0_178 = 26 ∧ verseTotal .Hebrew v0_178 = 1702 := ⟨rfl, rfl⟩

/-- Job 8:20 (Pym 28, 1216). -/
def v0_179 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Alef, .Lamed],
    [.Lamed, .Alef],
    [.Yod, .Mem, .Alef, .Samekh],
    [.Tav, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Zayin, .Yod, .Qof],
    [.Bet, .Yod, .Dalet],
    [.Mem, .Resh, .Ayin, .Yod, .MemFinal]
  ]
theorem v0_179_pair : verseCount .Hebrew v0_179 = 28 ∧ verseTotal .Hebrew v0_179 = 1216 := ⟨rfl, rfl⟩

/-- Job 8:21 (Pym 24, 2180). -/
def v0_180 : VerseOf .Hebrew := [
    [.Ayin, .Dalet],
    [.Yod, .Mem, .Lamed, .He],
    [.Shin, .Het, .Vav, .Qof],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Tav, .Resh, .Vav, .Ayin, .He]
  ]
theorem v0_180_pair : verseCount .Hebrew v0_180 = 24 ∧ verseTotal .Hebrew v0_180 = 2180 := ⟨rfl, rfl⟩

/-- Job 8:22 (Pym 27, 2210). -/
def v0_181 : VerseOf .Hebrew := [
    [.Shin, .Nun, .Alef, .Yod, .KafFinal],
    [.Yod, .Lamed, .Bet, .Shin, .Vav],
    [.Bet, .Shin, .Tav],
    [.Vav, .Alef, .He, .Lamed],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Alef, .Yod, .Nun, .Nun, .Vav]
  ]
theorem v0_181_pair : verseCount .Hebrew v0_181 = 27 ∧ verseTotal .Hebrew v0_181 = 2210 := ⟨rfl, rfl⟩

/-- Job 9:1 (Pym 13, 412). -/
def v0_182 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_182_pair : verseCount .Hebrew v0_182 = 13 ∧ verseTotal .Hebrew v0_182 = 412 := ⟨rfl, rfl⟩

/-- Job 9:2 (Pym 28, 1478). -/
def v0_183 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Kaf, .NunFinal],
    [.Vav, .Mem, .He],
    [.Yod, .Tsadi, .Dalet, .Qof],
    [.Alef, .Nun, .Vav, .Shin],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed]
  ]
theorem v0_183_pair : verseCount .Hebrew v0_183 = 28 ∧ verseTotal .Hebrew v0_183 = 1478 := ⟨rfl, rfl⟩

/-- Job 9:3 (Pym 29, 1424). -/
def v0_184 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Het, .Pe, .TsadiFinal],
    [.Lamed, .Resh, .Yod, .Bet],
    [.Ayin, .Mem, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .Nun, .Vav],
    [.Alef, .Het, .Tav],
    [.Mem, .Nun, .Yod],
    [.Alef, .Lamed, .PeFinal]
  ]
theorem v0_184_pair : verseCount .Hebrew v0_184 = 29 ∧ verseTotal .Hebrew v0_184 = 1424 := ⟨rfl, rfl⟩

/-- Job 9:4 (Pym 28, 1170). -/
def v0_185 : VerseOf .Hebrew := [
    [.Het, .Kaf, .MemFinal],
    [.Lamed, .Bet, .Bet],
    [.Vav, .Alef, .Mem, .Yod, .TsadiFinal],
    [.Kaf, .Het],
    [.Mem, .Yod],
    [.He, .Qof, .Shin, .He],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .MemFinal]
  ]
theorem v0_185_pair : verseCount .Hebrew v0_185 = 28 ∧ verseTotal .Hebrew v0_185 = 1170 := ⟨rfl, rfl⟩

/-- Job 9:5 (Pym 28, 1742). -/
def v0_186 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tav, .Yod, .Qof],
    [.He, .Resh, .Yod, .MemFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Pe, .Kaf, .MemFinal],
    [.Bet, .Alef, .Pe, .Vav]
  ]
theorem v0_186_pair : verseCount .Hebrew v0_186 = 28 ∧ verseTotal .Hebrew v0_186 = 1742 := ⟨rfl, rfl⟩

/-- Job 9:6 (Pym 29, 1594). -/
def v0_187 : VerseOf .Hebrew := [
    [.He, .Mem, .Resh, .Gimel, .Yod, .Zayin],
    [.Alef, .Resh, .TsadiFinal],
    [.Mem, .Mem, .Qof, .Vav, .Mem, .He],
    [.Vav, .Ayin, .Mem, .Vav, .Dalet, .Yod, .He],
    [.Yod, .Tav, .Pe, .Lamed, .Tsadi, .Vav, .NunFinal]
  ]
theorem v0_187_pair : verseCount .Hebrew v0_187 = 29 ∧ verseTotal .Hebrew v0_187 = 1594 := ⟨rfl, rfl⟩

/-- Job 9:7 (Pym 29, 1444). -/
def v0_188 : VerseOf .Hebrew := [
    [.He, .Alef, .Mem, .Resh],
    [.Lamed, .Het, .Resh, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Zayin, .Resh, .Het],
    [.Vav, .Bet, .Ayin, .Dalet],
    [.Kaf, .Vav, .Kaf, .Bet, .Yod, .MemFinal],
    [.Yod, .Het, .Tav, .MemFinal]
  ]
theorem v0_188_pair : verseCount .Hebrew v0_188 = 29 ∧ verseTotal .Hebrew v0_188 = 1444 := ⟨rfl, rfl⟩

/-- Job 9:8 (Pym 24, 1334). -/
def v0_189 : VerseOf .Hebrew := [
    [.Nun, .Tet, .He],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Bet, .Dalet, .Vav],
    [.Vav, .Dalet, .Vav, .Resh, .KafFinal],
    [.Ayin, .Lamed],
    [.Bet, .Mem, .Tav, .Yod],
    [.Yod, .MemFinal]
  ]
theorem v0_189_pair : verseCount .Hebrew v0_189 = 24 ∧ verseTotal .Hebrew v0_189 = 1334 := ⟨rfl, rfl⟩

/-- Job 9:9 (Pym 22, 1664). -/
def v0_190 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Ayin, .Shin],
    [.Kaf, .Samekh, .Yod, .Lamed],
    [.Vav, .Kaf, .Yod, .Mem, .He],
    [.Vav, .Het, .Dalet, .Resh, .Yod],
    [.Tav, .Mem, .NunFinal]
  ]
theorem v0_190_pair : verseCount .Hebrew v0_190 = 22 ∧ verseTotal .Hebrew v0_190 = 1664 := ⟨rfl, rfl⟩

/-- Job 9:10 (Pym 32, 2349). -/
def v0_191 : VerseOf .Hebrew := [
    [.Ayin, .Shin, .He],
    [.Gimel, .Dalet, .Lamed, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Het, .Qof, .Resh],
    [.Vav, .Nun, .Pe, .Lamed, .Alef, .Vav, .Tav],
    [.Ayin, .Dalet],
    [.Alef, .Yod, .NunFinal],
    [.Mem, .Samekh, .Pe, .Resh]
  ]
theorem v0_191_pair : verseCount .Hebrew v0_191 = 32 ∧ verseTotal .Hebrew v0_191 = 2349 := ⟨rfl, rfl⟩

/-- Job 9:11 (Pym 30, 961). -/
def v0_192 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Resh, .Alef, .He],
    [.Vav, .Yod, .Het, .Lamed, .PeFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Bet, .Yod, .NunFinal],
    [.Lamed, .Vav]
  ]
theorem v0_192_pair : verseCount .Hebrew v0_192 = 30 ∧ verseTotal .Hebrew v0_192 = 961 := ⟨rfl, rfl⟩

/-- Job 9:12 (Pym 30, 2149). -/
def v0_193 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Het, .Tav, .PeFinal],
    [.Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .Vav],
    [.Mem, .Yod],
    [.Yod, .Alef, .Mem, .Resh],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Mem, .He],
    [.Tav, .Ayin, .Shin, .He]
  ]
theorem v0_193_pair : verseCount .Hebrew v0_193 = 30 ∧ verseTotal .Hebrew v0_193 = 2149 := ⟨rfl, rfl⟩

/-- Job 9:13 (Pym 28, 2112). -/
def v0_194 : VerseOf .Hebrew := [
    [.Alef, .Lamed, .Vav, .He],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Yod, .Bet],
    [.Alef, .Pe, .Vav],
    [.Tav, .Het, .Tav, .Vav],
    [.Shin, .Het, .Het, .Vav],
    [.Ayin, .Zayin, .Resh, .Yod],
    [.Resh, .He, .Bet]
  ]
theorem v0_194_pair : verseCount .Hebrew v0_194 = 28 ∧ verseTotal .Hebrew v0_194 = 2112 := ⟨rfl, rfl⟩

/-- Job 9:14 (Pym 25, 917). -/
def v0_195 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Nun, .Nun, .Vav],
    [.Alef, .Bet, .Het, .Resh, .He],
    [.Dalet, .Bet, .Resh, .Yod],
    [.Ayin, .Mem, .Vav]
  ]
theorem v0_195_pair : verseCount .Hebrew v0_195 = 25 ∧ verseTotal .Hebrew v0_195 = 917 := ⟨rfl, rfl⟩

/-- Job 9:15 (Pym 27, 2281). -/
def v0_196 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Alef, .MemFinal],
    [.Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Ayin, .Nun, .He],
    [.Lamed, .Mem, .Shin, .Pe, .Tet, .Yod],
    [.Alef, .Tav, .Het, .Nun, .NunFinal]
  ]
theorem v0_196_pair : verseCount .Hebrew v0_196 = 27 ∧ verseTotal .Hebrew v0_196 = 2281 := ⟨rfl, rfl⟩

/-- Job 9:16 (Pym 31, 1335). -/
def v0_197 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Qof, .Resh, .Alef, .Tav, .Yod],
    [.Vav, .Yod, .Ayin, .Nun, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Alef, .Mem, .Yod, .NunFinal],
    [.Kaf, .Yod],
    [.Yod, .Alef, .Zayin, .Yod, .NunFinal],
    [.Qof, .Vav, .Lamed, .Yod]
  ]
theorem v0_197_pair : verseCount .Hebrew v0_197 = 31 ∧ verseTotal .Hebrew v0_197 = 1335 := ⟨rfl, rfl⟩

/-- Job 9:17 (Pym 26, 2100). -/
def v0_198 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Shin, .Ayin, .Resh, .He],
    [.Yod, .Shin, .Vav, .Pe, .Nun, .Yod],
    [.Vav, .He, .Resh, .Bet, .He],
    [.Pe, .Tsadi, .Ayin, .Yod],
    [.Het, .Nun, .MemFinal]
  ]
theorem v0_198_pair : verseCount .Hebrew v0_198 = 26 ∧ verseTotal .Hebrew v0_198 = 2100 := ⟨rfl, rfl⟩

/-- Job 9:18 (Pym 28, 2084). -/
def v0_199 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Tav, .Nun, .Nun, .Yod],
    [.He, .Shin, .Bet],
    [.Resh, .Vav, .Het, .Yod],
    [.Kaf, .Yod],
    [.Yod, .Shin, .Bet, .Ayin, .Nun, .Yod],
    [.Mem, .Mem, .Resh, .Resh, .Yod, .MemFinal]
  ]
theorem v0_199_pair : verseCount .Hebrew v0_199 = 28 ∧ verseTotal .Hebrew v0_199 = 2084 := ⟨rfl, rfl⟩

/-- Job 9:19 (Pym 29, 1016). -/
def v0_200 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Kaf, .Het],
    [.Alef, .Mem, .Yod, .TsadiFinal],
    [.He, .Nun, .He],
    [.Vav, .Alef, .MemFinal],
    [.Lamed, .Mem, .Shin, .Pe, .Tet],
    [.Mem, .Yod],
    [.Yod, .Vav, .Ayin, .Yod, .Dalet, .Nun, .Yod]
  ]
theorem v0_200_pair : verseCount .Hebrew v0_200 = 29 ∧ verseTotal .Hebrew v0_200 = 1016 := ⟨rfl, rfl⟩

/-- Job 9:20 (Pym 27, 2023). -/
def v0_201 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tsadi, .Dalet, .Qof],
    [.Pe, .Yod],
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Qof, .Shin, .Nun, .Yod]
  ]
theorem v0_201_pair : verseCount .Hebrew v0_201 = 27 ∧ verseTotal .Hebrew v0_201 = 2023 := ⟨rfl, rfl⟩

/-- Job 9:21 (Pym 21, 1177). -/
def v0_202 : VerseOf .Hebrew := [
    [.Tav, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Dalet, .Ayin],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Mem, .Alef, .Samekh],
    [.Het, .Yod, .Yod]
  ]
theorem v0_202_pair : verseCount .Hebrew v0_202 = 21 ∧ verseTotal .Hebrew v0_202 = 1177 := ⟨rfl, rfl⟩

/-- Job 9:22 (Pym 28, 2369). -/
def v0_203 : VerseOf .Hebrew := [
    [.Alef, .Het, .Tav],
    [.He, .Yod, .Alef],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Alef, .Mem, .Resh, .Tav, .Yod],
    [.Tav, .MemFinal],
    [.Vav, .Resh, .Shin, .Ayin],
    [.He, .Vav, .Alef],
    [.Mem, .Kaf, .Lamed, .He]
  ]
theorem v0_203_pair : verseCount .Hebrew v0_203 = 28 ∧ verseTotal .Hebrew v0_203 = 2369 := ⟨rfl, rfl⟩

/-- Job 9:23 (Pym 25, 2180). -/
def v0_204 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Shin, .Vav, .Tet],
    [.Yod, .Mem, .Yod, .Tav],
    [.Pe, .Tav, .Alef, .MemFinal],
    [.Lamed, .Mem, .Samekh, .Tav],
    [.Nun, .Qof, .Yod, .MemFinal],
    [.Yod, .Lamed, .Ayin, .Gimel]
  ]
theorem v0_204_pair : verseCount .Hebrew v0_204 = 25 ∧ verseTotal .Hebrew v0_204 = 2180 := ⟨rfl, rfl⟩

/-- Job 9:24 (Pym 38, 2243). -/
def v0_205 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Nun, .Tav, .Nun, .He],
    [.Bet, .Yod, .Dalet],
    [.Resh, .Shin, .Ayin],
    [.Pe, .Nun, .Yod],
    [.Shin, .Pe, .Tet, .Yod, .He],
    [.Yod, .Kaf, .Samekh, .He],
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.Alef, .Pe, .Vav, .Alef],
    [.Mem, .Yod],
    [.He, .Vav, .Alef]
  ]
theorem v0_205_pair : verseCount .Hebrew v0_205 = 38 ∧ verseTotal .Hebrew v0_205 = 2243 := ⟨rfl, rfl⟩

/-- Job 9:25 (Pym 25, 1068). -/
def v0_206 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Mem, .Yod],
    [.Qof, .Lamed, .Vav],
    [.Mem, .Nun, .Yod],
    [.Resh, .TsadiFinal],
    [.Bet, .Resh, .Het, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Alef, .Vav],
    [.Tet, .Vav, .Bet, .He]
  ]
theorem v0_206_pair : verseCount .Hebrew v0_206 = 25 ∧ verseTotal .Hebrew v0_206 = 1068 := ⟨rfl, rfl⟩

/-- Job 9:26 (Pym 28, 1765). -/
def v0_207 : VerseOf .Hebrew := [
    [.Het, .Lamed, .Pe, .Vav],
    [.Ayin, .MemFinal],
    [.Alef, .Nun, .Yod, .Vav, .Tav],
    [.Alef, .Bet, .He],
    [.Kaf, .Nun, .Shin, .Resh],
    [.Yod, .Tet, .Vav, .Shin],
    [.Ayin, .Lamed, .Yod],
    [.Alef, .Kaf, .Lamed]
  ]
theorem v0_207_pair : verseCount .Hebrew v0_207 = 28 ∧ verseTotal .Hebrew v0_207 = 1765 := ⟨rfl, rfl⟩

/-- Job 9:27 (Pym 30, 1236). -/
def v0_208 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Mem, .Resh, .Yod],
    [.Alef, .Shin, .Kaf, .Het, .He],
    [.Shin, .Yod, .Het, .Yod],
    [.Alef, .Ayin, .Zayin, .Bet, .He],
    [.Pe, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Lamed, .Yod, .Gimel, .He]
  ]
theorem v0_208_pair : verseCount .Hebrew v0_208 = 30 ∧ verseTotal .Hebrew v0_208 = 1236 := ⟨rfl, rfl⟩

/-- Job 9:28 (Pym 26, 2410). -/
def v0_209 : VerseOf .Hebrew := [
    [.Yod, .Gimel, .Resh, .Tav, .Yod],
    [.Kaf, .Lamed],
    [.Ayin, .Tsadi, .Bet, .Tav, .Yod],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Qof, .Nun, .Yod]
  ]
theorem v0_209_pair : verseCount .Hebrew v0_209 = 26 ∧ verseTotal .Hebrew v0_209 = 2410 := ⟨rfl, rfl⟩

/-- Job 9:29 (Pym 20, 860). -/
def v0_210 : VerseOf .Hebrew := [
    [.Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Resh, .Shin, .Ayin],
    [.Lamed, .Mem, .He],
    [.Zayin, .He],
    [.He, .Bet, .Lamed],
    [.Alef, .Yod, .Gimel, .Ayin]
  ]
theorem v0_210_pair : verseCount .Hebrew v0_210 = 20 ∧ verseTotal .Hebrew v0_210 = 860 := ⟨rfl, rfl⟩

/-- Job 9:30 (Pym 28, 2303). -/
def v0_211 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.He, .Tav, .Resh, .Het, .Tsadi, .Tav, .Yod],
    [.Bet, .Mem, .Vav],
    [.Shin, .Lamed, .Gimel],
    [.Vav, .He, .Zayin, .Kaf, .Vav, .Tav, .Yod],
    [.Bet, .Bet, .Resh],
    [.Kaf, .Pe, .Yod]
  ]
theorem v0_211_pair : verseCount .Hebrew v0_211 = 28 ∧ verseTotal .Hebrew v0_211 = 2303 := ⟨rfl, rfl⟩

/-- Job 9:31 (Pym 25, 2549). -/
def v0_212 : VerseOf .Hebrew := [
    [.Alef, .Zayin],
    [.Bet, .Shin, .Het, .Tav],
    [.Tav, .Tet, .Bet, .Lamed, .Nun, .Yod],
    [.Vav, .Tav, .Ayin, .Bet, .Vav, .Nun, .Yod],
    [.Shin, .Lamed, .Mem, .Vav, .Tav, .Yod]
  ]
theorem v0_212_pair : verseCount .Hebrew v0_212 = 25 ∧ verseTotal .Hebrew v0_212 = 2549 := ⟨rfl, rfl⟩

/-- Job 9:32 (Pym 29, 1187). -/
def v0_213 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Shin],
    [.Kaf, .Mem, .Nun, .Yod],
    [.Alef, .Ayin, .Nun, .Nun, .Vav],
    [.Nun, .Bet, .Vav, .Alef],
    [.Yod, .Het, .Dalet, .Vav],
    [.Bet, .Mem, .Shin, .Pe, .Tet]
  ]
theorem v0_213_pair : verseCount .Hebrew v0_213 = 29 ∧ verseTotal .Hebrew v0_213 = 1187 := ⟨rfl, rfl⟩

/-- Job 9:33 (Pym 28, 1799). -/
def v0_214 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Shin],
    [.Bet, .Yod, .Nun, .Yod, .Nun, .Vav],
    [.Mem, .Vav, .Kaf, .Yod, .Het],
    [.Yod, .Shin, .Tav],
    [.Yod, .Dalet, .Vav],
    [.Ayin, .Lamed],
    [.Shin, .Nun, .Yod, .Nun, .Vav]
  ]
theorem v0_214_pair : verseCount .Hebrew v0_214 = 28 ∧ verseTotal .Hebrew v0_214 = 1799 := ⟨rfl, rfl⟩

/-- Job 9:34 (Pym 24, 2153). -/
def v0_215 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Resh],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.Shin, .Bet, .Tet, .Vav],
    [.Vav, .Alef, .Mem, .Tav, .Vav],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v0_215_pair : verseCount .Hebrew v0_215 = 24 ∧ verseTotal .Hebrew v0_215 = 2153 := ⟨rfl, rfl⟩

/-- Job 9:35 (Pym 28, 853). -/
def v0_216 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Yod, .Resh, .Alef, .Nun, .Vav],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Kaf, .NunFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Ayin, .Mem, .Dalet, .Yod]
  ]
theorem v0_216_pair : verseCount .Hebrew v0_216 = 28 ∧ verseTotal .Hebrew v0_216 = 853 := ⟨rfl, rfl⟩

/-- Job 10:1 (Pym 36, 2051). -/
def v0_217 : VerseOf .Hebrew := [
    [.Nun, .Qof, .Tet, .He],
    [.Nun, .Pe, .Shin, .Yod],
    [.Bet, .Het, .Yod, .Yod],
    [.Alef, .Ayin, .Zayin, .Bet, .He],
    [.Ayin, .Lamed, .Yod],
    [.Shin, .Yod, .Het, .Yod],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Bet, .Mem, .Resh],
    [.Nun, .Pe, .Shin, .Yod]
  ]
theorem v0_217_pair : verseCount .Hebrew v0_217 = 36 ∧ verseTotal .Hebrew v0_217 = 2051 := ⟨rfl, rfl⟩

/-- Job 10:2 (Pym 35, 2357). -/
def v0_218 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Resh],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Alef, .Lamed],
    [.Tav, .Resh, .Shin, .Yod, .Ayin, .Nun, .Yod],
    [.He, .Vav, .Dalet, .Yod, .Ayin, .Nun, .Yod],
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Tav, .Resh, .Yod, .Bet, .Nun, .Yod]
  ]
theorem v0_218_pair : verseCount .Hebrew v0_218 = 35 ∧ verseTotal .Hebrew v0_218 = 2357 := ⟨rfl, rfl⟩

/-- Job 10:3 (Pym 42, 3573). -/
def v0_219 : VerseOf .Hebrew := [
    [.He, .Tet, .Vav, .Bet],
    [.Lamed, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Shin, .Qof],
    [.Kaf, .Yod],
    [.Tav, .Mem, .Alef, .Samekh],
    [.Yod, .Gimel, .Yod, .Ayin],
    [.Kaf, .Pe, .Yod, .KafFinal],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Tsadi, .Tav],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.He, .Vav, .Pe, .Ayin, .Tav]
  ]
theorem v0_219_pair : verseCount .Hebrew v0_219 = 42 ∧ verseTotal .Hebrew v0_219 = 3573 := ⟨rfl, rfl⟩

/-- Job 10:4 (Pym 25, 2328). -/
def v0_220 : VerseOf .Hebrew := [
    [.He, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Shin, .Resh],
    [.Lamed, .KafFinal],
    [.Alef, .MemFinal],
    [.Kaf, .Resh, .Alef, .Vav, .Tav],
    [.Alef, .Nun, .Vav, .Shin],
    [.Tav, .Resh, .Alef, .He]
  ]
theorem v0_220_pair : verseCount .Hebrew v0_220 = 25 ∧ verseTotal .Hebrew v0_220 = 2328 := ⟨rfl, rfl⟩

/-- Job 10:5 (Pym 28, 1634). -/
def v0_221 : VerseOf .Hebrew := [
    [.He, .Kaf, .Yod, .Mem, .Yod],
    [.Alef, .Nun, .Vav, .Shin],
    [.Yod, .Mem, .Yod, .KafFinal],
    [.Alef, .MemFinal],
    [.Shin, .Nun, .Vav, .Tav, .Yod, .KafFinal],
    [.Kaf, .Yod, .Mem, .Yod],
    [.Gimel, .Bet, .Resh]
  ]
theorem v0_221_pair : verseCount .Hebrew v0_221 = 28 ∧ verseTotal .Hebrew v0_221 = 1634 := ⟨rfl, rfl⟩

/-- Job 10:6 (Pym 23, 2372). -/
def v0_222 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Bet, .Qof, .Shin],
    [.Lamed, .Ayin, .Vav, .Nun, .Yod],
    [.Vav, .Lamed, .Het, .Tet, .Alef, .Tav, .Yod],
    [.Tav, .Dalet, .Resh, .Vav, .Shin]
  ]
theorem v0_222_pair : verseCount .Hebrew v0_222 = 23 ∧ verseTotal .Hebrew v0_222 = 2372 := ⟨rfl, rfl⟩

/-- Job 10:7 (Pym 26, 1537). -/
def v0_223 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Dalet, .Ayin, .Tav, .KafFinal],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Resh, .Shin, .Ayin],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Yod, .Dalet, .KafFinal],
    [.Mem, .Tsadi, .Yod, .Lamed]
  ]
theorem v0_223_pair : verseCount .Hebrew v0_223 = 26 ∧ verseTotal .Hebrew v0_223 = 1537 := ⟨rfl, rfl⟩

/-- Job 10:8 (Pym 31, 1388). -/
def v0_224 : VerseOf .Hebrew := [
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Ayin, .Tsadi, .Bet, .Vav, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Shin, .Vav, .Nun, .Yod],
    [.Yod, .Het, .Dalet],
    [.Samekh, .Bet, .Yod, .Bet],
    [.Vav, .Tav, .Bet, .Lamed, .Ayin, .Nun, .Yod]
  ]
theorem v0_224_pair : verseCount .Hebrew v0_224 = 31 ∧ verseTotal .Hebrew v0_224 = 1388 := ⟨rfl, rfl⟩

/-- Job 10:9 (Pym 29, 2575). -/
def v0_225 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh],
    [.Nun, .Alef],
    [.Kaf, .Yod],
    [.Kaf, .Het, .Mem, .Resh],
    [.Ayin, .Shin, .Yod, .Tav, .Nun, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Ayin, .Pe, .Resh],
    [.Tav, .Shin, .Yod, .Bet, .Nun, .Yod]
  ]
theorem v0_225_pair : verseCount .Hebrew v0_225 = 29 ∧ verseTotal .Hebrew v0_225 = 2575 := ⟨rfl, rfl⟩

/-- Job 10:10 (Pym 26, 1723). -/
def v0_226 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Kaf, .Het, .Lamed, .Bet],
    [.Tav, .Tav, .Yod, .Kaf, .Nun, .Yod],
    [.Vav, .Kaf, .Gimel, .Bet, .Nun, .He],
    [.Tav, .Qof, .Pe, .Yod, .Alef, .Nun, .Yod]
  ]
theorem v0_226_pair : verseCount .Hebrew v0_226 = 26 ∧ verseTotal .Hebrew v0_226 = 1723 := ⟨rfl, rfl⟩

/-- Job 10:11 (Pym 33, 2833). -/
def v0_227 : VerseOf .Hebrew := [
    [.Ayin, .Vav, .Resh],
    [.Vav, .Bet, .Shin, .Resh],
    [.Tav, .Lamed, .Bet, .Yod, .Shin, .Nun, .Yod],
    [.Vav, .Bet, .Ayin, .Tsadi, .Mem, .Vav, .Tav],
    [.Vav, .Gimel, .Yod, .Dalet, .Yod, .MemFinal],
    [.Tav, .Samekh, .Kaf, .Kaf, .Nun, .Yod]
  ]
theorem v0_227_pair : verseCount .Hebrew v0_227 = 33 ∧ verseTotal .Hebrew v0_227 = 2833 := ⟨rfl, rfl⟩

/-- Job 10:12 (Pym 30, 2429). -/
def v0_228 : VerseOf .Hebrew := [
    [.Het, .Yod, .Yod, .MemFinal],
    [.Vav, .Het, .Samekh, .Dalet],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Pe, .Qof, .Dalet, .Tav, .KafFinal],
    [.Shin, .Mem, .Resh, .He],
    [.Resh, .Vav, .Het, .Yod]
  ]
theorem v0_228_pair : verseCount .Hebrew v0_228 = 30 ∧ verseTotal .Hebrew v0_228 = 2429 := ⟨rfl, rfl⟩

/-- Job 10:13 (Pym 26, 1780). -/
def v0_229 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Lamed, .He],
    [.Tsadi, .Pe, .Nun, .Tav],
    [.Bet, .Lamed, .Bet, .Bet, .KafFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Zayin, .Alef, .Tav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_229_pair : verseCount .Hebrew v0_229 = 26 ∧ verseTotal .Hebrew v0_229 = 1780 := ⟨rfl, rfl⟩

/-- Job 10:14 (Pym 27, 2298). -/
def v0_230 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Tet, .Alef, .Tav, .Yod],
    [.Vav, .Shin, .Mem, .Resh, .Tav, .Nun, .Yod],
    [.Vav, .Mem, .Ayin, .Vav, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Tav, .Nun, .Qof, .Nun, .Yod]
  ]
theorem v0_230_pair : verseCount .Hebrew v0_230 = 27 ∧ verseTotal .Hebrew v0_230 = 2298 := ⟨rfl, rfl⟩

/-- Job 10:15 (Pym 43, 3496). -/
def v0_231 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Resh, .Shin, .Ayin, .Tav, .Yod],
    [.Alef, .Lamed, .Lamed, .Yod],
    [.Lamed, .Yod],
    [.Vav, .Tsadi, .Dalet, .Qof, .Tav, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Alef],
    [.Resh, .Alef, .Shin, .Yod],
    [.Shin, .Bet, .Ayin],
    [.Qof, .Lamed, .Vav, .NunFinal],
    [.Vav, .Resh, .Alef, .He],
    [.Ayin, .Nun, .Yod, .Yod]
  ]
theorem v0_231_pair : verseCount .Hebrew v0_231 = 43 ∧ verseTotal .Hebrew v0_231 = 3496 := ⟨rfl, rfl⟩

/-- Job 10:16 (Pym 26, 2574). -/
def v0_232 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Alef, .He],
    [.Kaf, .Shin, .Het, .Lamed],
    [.Tav, .Tsadi, .Vav, .Dalet, .Nun, .Yod],
    [.Vav, .Tav, .Shin, .Bet],
    [.Tav, .Tav, .Pe, .Lamed, .Alef],
    [.Bet, .Yod]
  ]
theorem v0_232_pair : verseCount .Hebrew v0_232 = 26 ∧ verseTotal .Hebrew v0_232 = 2574 := ⟨rfl, rfl⟩

/-- Job 10:17 (Pym 37, 2778). -/
def v0_233 : VerseOf .Hebrew := [
    [.Tav, .Het, .Dalet, .Shin],
    [.Ayin, .Dalet, .Yod, .KafFinal],
    [.Nun, .Gimel, .Dalet, .Yod],
    [.Vav, .Tav, .Resh, .Bet],
    [.Kaf, .Ayin, .Shin, .KafFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Het, .Lamed, .Yod, .Pe, .Vav, .Tav],
    [.Vav, .Tsadi, .Bet, .Alef],
    [.Ayin, .Mem, .Yod]
  ]
theorem v0_233_pair : verseCount .Hebrew v0_233 = 37 ∧ verseTotal .Hebrew v0_233 = 2778 := ⟨rfl, rfl⟩

/-- Job 10:18 (Pym 29, 1833). -/
def v0_234 : VerseOf .Hebrew := [
    [.Vav, .Lamed, .Mem, .He],
    [.Mem, .Resh, .Het, .MemFinal],
    [.He, .Tsadi, .Alef, .Tav, .Nun, .Yod],
    [.Alef, .Gimel, .Vav, .Ayin],
    [.Vav, .Ayin, .Yod, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Alef, .Nun, .Yod]
  ]
theorem v0_234_pair : verseCount .Hebrew v0_234 = 29 ∧ verseTotal .Hebrew v0_234 = 1833 := ⟨rfl, rfl⟩

/-- Job 10:19 (Pym 27, 1480). -/
def v0_235 : VerseOf .Hebrew := [
    [.Kaf, .Alef, .Shin, .Resh],
    [.Lamed, .Alef],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Alef, .He, .Yod, .He],
    [.Mem, .Bet, .Tet, .NunFinal],
    [.Lamed, .Qof, .Bet, .Resh],
    [.Alef, .Vav, .Bet, .Lamed]
  ]
theorem v0_235_pair : verseCount .Hebrew v0_235 = 27 ∧ verseTotal .Hebrew v0_235 = 1480 := ⟨rfl, rfl⟩

/-- Job 10:20 (Pym 31, 1303). -/
def v0_236 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Mem, .Ayin, .Tet],
    [.Yod, .Mem, .Yod],
    [.Yod, .Het, .Dalet, .Lamed],
    [.Yod, .Shin, .Yod, .Tav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Bet, .Lamed, .Yod, .Gimel, .He],
    [.Mem, .Ayin, .Tet]
  ]
theorem v0_236_pair : verseCount .Hebrew v0_236 = 31 ∧ verseTotal .Hebrew v0_236 = 1303 := ⟨rfl, rfl⟩

/-- Job 10:21 (Pym 28, 1870). -/
def v0_237 : VerseOf .Hebrew := [
    [.Bet, .Tet, .Resh, .MemFinal],
    [.Alef, .Lamed, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Resh, .TsadiFinal],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_237_pair : verseCount .Hebrew v0_237 = 28 ∧ verseTotal .Hebrew v0_237 = 1870 := ⟨rfl, rfl⟩

/-- Job 10:22 (Pym 37, 2683). -/
def v0_238 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Ayin, .Yod, .Pe, .Tav, .He],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Pe, .Lamed],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Samekh, .Dalet, .Resh, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Ayin],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Pe, .Lamed]
  ]
theorem v0_238_pair : verseCount .Hebrew v0_238 = 37 ∧ verseTotal .Hebrew v0_238 = 2683 := ⟨rfl, rfl⟩

/-- Job 11:1 (Pym 18, 1338). -/
def v0_239 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Tsadi, .Pe, .Resh],
    [.He, .Nun, .Ayin, .Mem, .Tav, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_239_pair : verseCount .Hebrew v0_239 = 18 ∧ verseTotal .Hebrew v0_239 = 1338 := ⟨rfl, rfl⟩

/-- Job 11:2 (Pym 29, 2021). -/
def v0_240 : VerseOf .Hebrew := [
    [.He, .Resh, .Bet],
    [.Dalet, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Nun, .He],
    [.Vav, .Alef, .MemFinal],
    [.Alef, .Yod, .Shin],
    [.Shin, .Pe, .Tav, .Yod, .MemFinal],
    [.Yod, .Tsadi, .Dalet, .Qof]
  ]
theorem v0_240_pair : verseCount .Hebrew v0_240 = 29 ∧ verseTotal .Hebrew v0_240 = 2021 := ⟨rfl, rfl⟩

/-- Job 11:3 (Pym 27, 1766). -/
def v0_241 : VerseOf .Hebrew := [
    [.Bet, .Dalet, .Yod, .KafFinal],
    [.Mem, .Tav, .Yod, .MemFinal],
    [.Yod, .Het, .Resh, .Yod, .Shin, .Vav],
    [.Vav, .Tav, .Lamed, .Ayin, .Gimel],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Kaf, .Lamed, .MemFinal]
  ]
theorem v0_241_pair : verseCount .Hebrew v0_241 = 27 ∧ verseTotal .Hebrew v0_241 = 1766 := ⟨rfl, rfl⟩

/-- Job 11:4 (Pym 25, 1627). -/
def v0_242 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Alef, .Mem, .Resh],
    [.Zayin, .KafFinal],
    [.Lamed, .Qof, .Het, .Yod],
    [.Vav, .Bet, .Resh],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_242_pair : verseCount .Hebrew v0_242 = 25 ∧ verseTotal .Hebrew v0_242 = 1627 := ⟨rfl, rfl⟩

/-- Job 11:5 (Pym 30, 2271). -/
def v0_243 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Dalet, .Bet, .Resh],
    [.Vav, .Yod, .Pe, .Tav, .Het],
    [.Shin, .Pe, .Tav, .Yod, .Vav],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_243_pair : verseCount .Hebrew v0_243 = 30 ∧ verseTotal .Hebrew v0_243 = 2271 := ⟨rfl, rfl⟩

/-- Job 11:6 (Pym 48, 2756). -/
def v0_244 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .KafFinal],
    [.Tav, .Ayin, .Lamed, .Mem, .Vav, .Tav],
    [.Het, .Kaf, .Mem, .He],
    [.Kaf, .Yod],
    [.Kaf, .Pe, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Tav, .Vav, .Shin, .Yod, .He],
    [.Vav, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Yod, .Shin, .He],
    [.Lamed, .KafFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Mem, .Ayin, .Vav, .Nun, .KafFinal]
  ]
theorem v0_244_pair : verseCount .Hebrew v0_244 = 48 ∧ verseTotal .Hebrew v0_244 = 2756 := ⟨rfl, rfl⟩

/-- Job 11:7 (Pym 28, 2706). -/
def v0_245 : VerseOf .Hebrew := [
    [.He, .Het, .Qof, .Resh],
    [.Alef, .Lamed, .Vav, .He],
    [.Tav, .Mem, .Tsadi, .Alef],
    [.Alef, .MemFinal],
    [.Ayin, .Dalet],
    [.Tav, .Kaf, .Lamed, .Yod, .Tav],
    [.Shin, .Dalet, .Yod],
    [.Tav, .Mem, .Tsadi, .Alef]
  ]
theorem v0_245_pair : verseCount .Hebrew v0_245 = 28 ∧ verseTotal .Hebrew v0_245 = 2706 := ⟨rfl, rfl⟩

/-- Job 11:8 (Pym 28, 2146). -/
def v0_246 : VerseOf .Hebrew := [
    [.Gimel, .Bet, .He, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Mem, .He],
    [.Tav, .Pe, .Ayin, .Lamed],
    [.Ayin, .Mem, .Qof, .He],
    [.Mem, .Shin, .Alef, .Vav, .Lamed],
    [.Mem, .He],
    [.Tav, .Dalet, .Ayin]
  ]
theorem v0_246_pair : verseCount .Hebrew v0_246 = 28 ∧ verseTotal .Hebrew v0_246 = 2146 := ⟨rfl, rfl⟩

/-- Job 11:9 (Pym 21, 977). -/
def v0_247 : VerseOf .Hebrew := [
    [.Alef, .Resh, .Kaf, .He],
    [.Mem, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Dalet, .He],
    [.Vav, .Resh, .Het, .Bet, .He],
    [.Mem, .Nun, .Yod],
    [.Yod, .MemFinal]
  ]
theorem v0_247_pair : verseCount .Hebrew v0_247 = 21 ∧ verseTotal .Hebrew v0_247 = 977 := ⟨rfl, rfl⟩

/-- Job 11:10 (Pym 27, 1053). -/
def v0_248 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Het, .Lamed, .PeFinal],
    [.Vav, .Yod, .Samekh, .Gimel, .Yod, .Resh],
    [.Vav, .Yod, .Qof, .He, .Yod, .Lamed],
    [.Vav, .Mem, .Yod],
    [.Yod, .Shin, .Yod, .Bet, .Nun, .Vav]
  ]
theorem v0_248_pair : verseCount .Hebrew v0_248 = 27 ∧ verseTotal .Hebrew v0_248 = 1053 := ⟨rfl, rfl⟩

/-- Job 11:11 (Pym 30, 1712). -/
def v0_249 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Mem, .Tav, .Yod],
    [.Shin, .Vav, .Alef],
    [.Vav, .Yod, .Resh, .Alef],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tav, .Bet, .Vav, .Nun, .NunFinal]
  ]
theorem v0_249_pair : verseCount .Hebrew v0_249 = 30 ∧ verseTotal .Hebrew v0_249 = 1712 := ⟨rfl, rfl⟩

/-- Job 11:12 (Pym 26, 1083). -/
def v0_250 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Nun, .Bet, .Vav, .Bet],
    [.Yod, .Lamed, .Bet, .Bet],
    [.Vav, .Ayin, .Yod, .Resh],
    [.Pe, .Resh, .Alef],
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Vav, .Lamed, .Dalet]
  ]
theorem v0_250_pair : verseCount .Hebrew v0_250 = 26 ∧ verseTotal .Hebrew v0_250 = 1083 := ⟨rfl, rfl⟩

/-- Job 11:13 (Pym 26, 2143). -/
def v0_251 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Tav, .He],
    [.He, .Kaf, .Yod, .Nun, .Vav, .Tav],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Pe, .Resh, .Shin, .Tav],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Kaf, .Pe, .KafFinal]
  ]
theorem v0_251_pair : verseCount .Hebrew v0_251 = 26 ∧ verseTotal .Hebrew v0_251 = 2143 := ⟨rfl, rfl⟩

/-- Job 11:14 (Pym 33, 1454). -/
def v0_252 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .KafFinal],
    [.He, .Resh, .Het, .Yod, .Qof, .He, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Tav, .Shin, .Kaf, .NunFinal],
    [.Bet, .Alef, .He, .Lamed, .Yod, .KafFinal],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v0_252_pair : verseCount .Hebrew v0_252 = 33 ∧ verseTotal .Hebrew v0_252 = 1454 := ⟨rfl, rfl⟩

/-- Job 11:15 (Pym 30, 2334). -/
def v0_253 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Zayin],
    [.Tav, .Shin, .Alef],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Mem, .Mem, .Vav, .MemFinal],
    [.Vav, .He, .Yod, .Yod, .Tav],
    [.Mem, .Tsadi, .Qof],
    [.Vav, .Lamed, .Alef],
    [.Tav, .Yod, .Resh, .Alef]
  ]
theorem v0_253_pair : verseCount .Hebrew v0_253 = 30 ∧ verseTotal .Hebrew v0_253 = 2334 := ⟨rfl, rfl⟩

/-- Job 11:16 (Pym 24, 2319). -/
def v0_254 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Alef, .Tav, .He],
    [.Ayin, .Mem, .Lamed],
    [.Tav, .Shin, .Kaf, .Het],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Ayin, .Bet, .Resh, .Vav],
    [.Tav, .Zayin, .Kaf, .Resh]
  ]
theorem v0_254_pair : verseCount .Hebrew v0_254 = 24 ∧ verseTotal .Hebrew v0_254 = 2319 := ⟨rfl, rfl⟩

/-- Job 11:17 (Pym 26, 1886). -/
def v0_255 : VerseOf .Hebrew := [
    [.Vav, .Mem, .Tsadi, .He, .Resh, .Yod, .MemFinal],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Het, .Lamed, .Dalet],
    [.Tav, .Ayin, .Pe, .He],
    [.Kaf, .Bet, .Qof, .Resh],
    [.Tav, .He, .Yod, .He]
  ]
theorem v0_255_pair : verseCount .Hebrew v0_255 = 26 ∧ verseTotal .Hebrew v0_255 = 1886 := ⟨rfl, rfl⟩

/-- Job 11:18 (Pym 26, 2741). -/
def v0_256 : VerseOf .Hebrew := [
    [.Vav, .Bet, .Tet, .Het, .Tav],
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Tav, .Qof, .Vav, .He],
    [.Vav, .Het, .Pe, .Resh, .Tav],
    [.Lamed, .Bet, .Tet, .Het],
    [.Tav, .Shin, .Kaf, .Bet]
  ]
theorem v0_256_pair : verseCount .Hebrew v0_256 = 26 ∧ verseTotal .Hebrew v0_256 = 2741 := ⟨rfl, rfl⟩

/-- Job 11:19 (Pym 26, 1489). -/
def v0_257 : VerseOf .Hebrew := [
    [.Vav, .Resh, .Bet, .Tsadi, .Tav],
    [.Vav, .Alef, .Yod, .NunFinal],
    [.Mem, .Het, .Resh, .Yod, .Dalet],
    [.Vav, .Het, .Lamed, .Vav],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Resh, .Bet, .Yod, .MemFinal]
  ]
theorem v0_257_pair : verseCount .Hebrew v0_257 = 26 ∧ verseTotal .Hebrew v0_257 = 1489 := ⟨rfl, rfl⟩

/-- Job 11:20 (Pym 40, 3095). -/
def v0_258 : VerseOf .Hebrew := [
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Tav, .Kaf, .Lamed, .Yod, .Nun, .He],
    [.Vav, .Mem, .Nun, .Vav, .Samekh],
    [.Alef, .Bet, .Dalet],
    [.Mem, .Nun, .He, .MemFinal],
    [.Vav, .Tav, .Qof, .Vav, .Tav, .MemFinal],
    [.Mem, .Pe, .Het],
    [.Nun, .Pe, .Shin]
  ]
theorem v0_258_pair : verseCount .Hebrew v0_258 = 40 ∧ verseTotal .Hebrew v0_258 = 3095 := ⟨rfl, rfl⟩

/-- Job 12:1 (Pym 13, 412). -/
def v0_259 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_259_pair : verseCount .Hebrew v0_259 = 13 ∧ verseTotal .Hebrew v0_259 = 412 := ⟨rfl, rfl⟩

/-- Job 12:2 (Pym 24, 1807). -/
def v0_260 : VerseOf .Hebrew := [
    [.Alef, .Mem, .Nun, .MemFinal],
    [.Kaf, .Yod],
    [.Alef, .Tav, .MemFinal],
    [.Ayin, .MemFinal],
    [.Vav, .Ayin, .Mem, .Kaf, .MemFinal],
    [.Tav, .Mem, .Vav, .Tav],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v0_260_pair : verseCount .Hebrew v0_260 = 24 ∧ verseTotal .Hebrew v0_260 = 1807 := ⟨rfl, rfl⟩

/-- Job 12:3 (Pym 38, 1235). -/
def v0_261 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Lamed, .Yod],
    [.Lamed, .Bet, .Bet],
    [.Kaf, .Mem, .Vav, .Kaf, .MemFinal],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Kaf, .MemFinal],
    [.Vav, .Alef, .Tav],
    [.Mem, .Yod],
    [.Alef, .Yod, .NunFinal],
    [.Kaf, .Mem, .Vav],
    [.Alef, .Lamed, .He]
  ]
theorem v0_261_pair : verseCount .Hebrew v0_261 = 38 ∧ verseTotal .Hebrew v0_261 = 1235 := ⟨rfl, rfl⟩

/-- Job 12:4 (Pym 38, 2368). -/
def v0_262 : VerseOf .Hebrew := [
    [.Shin, .Het, .Qof],
    [.Lamed, .Resh, .Ayin, .He, .Vav],
    [.Alef, .He, .Yod, .He],
    [.Qof, .Resh, .Alef],
    [.Lamed, .Alef, .Lamed, .Vav, .He],
    [.Vav, .Yod, .Ayin, .Nun, .He, .Vav],
    [.Shin, .Het, .Vav, .Qof],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Tav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_262_pair : verseCount .Hebrew v0_262 = 38 ∧ verseTotal .Hebrew v0_262 = 2368 := ⟨rfl, rfl⟩

/-- Job 12:5 (Pym 30, 2265). -/
def v0_263 : VerseOf .Hebrew := [
    [.Lamed, .Pe, .Yod, .Dalet],
    [.Bet, .Vav, .Zayin],
    [.Lamed, .Ayin, .Shin, .Tav, .Vav, .Tav],
    [.Shin, .Alef, .Nun, .NunFinal],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Lamed, .Mem, .Vav, .Ayin, .Dalet, .Yod],
    [.Resh, .Gimel, .Lamed]
  ]
theorem v0_263_pair : verseCount .Hebrew v0_263 = 30 ∧ verseTotal .Hebrew v0_263 = 2265 := ⟨rfl, rfl⟩

/-- Job 12:6 (Pym 47, 2205). -/
def v0_264 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Lamed, .Yod, .Vav],
    [.Alef, .He, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Shin, .Dalet, .Dalet, .Yod, .MemFinal],
    [.Vav, .Bet, .Tet, .Het, .Vav, .Tav],
    [.Lamed, .Mem, .Resh, .Gimel, .Yod, .Zayin, .Yod],
    [.Alef, .Lamed],
    [.Lamed, .Alef, .Shin, .Resh],
    [.He, .Bet, .Yod, .Alef],
    [.Alef, .Lamed, .Vav, .He],
    [.Bet, .Yod, .Dalet, .Vav]
  ]
theorem v0_264_pair : verseCount .Hebrew v0_264 = 47 ∧ verseTotal .Hebrew v0_264 = 2205 := ⟨rfl, rfl⟩

/-- Job 12:7 (Pym 34, 2174). -/
def v0_265 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Shin, .Alef, .Lamed],
    [.Nun, .Alef],
    [.Bet, .He, .Mem, .Vav, .Tav],
    [.Vav, .Tav, .Resh, .KafFinal],
    [.Vav, .Ayin, .Vav, .PeFinal],
    [.He, .Shin, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Gimel, .Dalet],
    [.Lamed, .KafFinal]
  ]
theorem v0_265_pair : verseCount .Hebrew v0_265 = 34 ∧ verseTotal .Hebrew v0_265 = 2174 := ⟨rfl, rfl⟩

/-- Job 12:8 (Pym 27, 1756). -/
def v0_266 : VerseOf .Hebrew := [
    [.Alef, .Vav],
    [.Shin, .Yod, .Het],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Resh, .KafFinal],
    [.Vav, .Yod, .Samekh, .Pe, .Resh, .Vav],
    [.Lamed, .KafFinal],
    [.Dalet, .Gimel, .Yod],
    [.He, .Yod, .MemFinal]
  ]
theorem v0_266_pair : verseCount .Hebrew v0_266 = 27 ∧ verseTotal .Hebrew v0_266 = 1756 := ⟨rfl, rfl⟩

/-- Job 12:9 (Pym 28, 1506). -/
def v0_267 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Bet, .Kaf, .Lamed],
    [.Alef, .Lamed, .He],
    [.Kaf, .Yod],
    [.Yod, .Dalet],
    [.Yod, .He, .Vav, .He],
    [.Ayin, .Shin, .Tav, .He],
    [.Zayin, .Alef, .Tav]
  ]
theorem v0_267_pair : verseCount .Hebrew v0_267 = 28 ∧ verseTotal .Hebrew v0_267 = 1506 := ⟨rfl, rfl⟩

/-- Job 12:10 (Pym 26, 2104). -/
def v0_268 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Nun, .Pe, .Shin],
    [.Kaf, .Lamed],
    [.Het, .Yod],
    [.Vav, .Resh, .Vav, .Het],
    [.Kaf, .Lamed],
    [.Bet, .Shin, .Resh],
    [.Alef, .Yod, .Shin]
  ]
theorem v0_268_pair : verseCount .Hebrew v0_268 = 26 ∧ verseTotal .Hebrew v0_268 = 2104 := ⟨rfl, rfl⟩

/-- Job 12:11 (Pym 26, 934). -/
def v0_269 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Alef, .Zayin, .NunFinal],
    [.Mem, .Lamed, .Yod, .NunFinal],
    [.Tav, .Bet, .Het, .NunFinal],
    [.Vav, .Het, .KafFinal],
    [.Alef, .Kaf, .Lamed],
    [.Yod, .Tet, .Ayin, .MemFinal],
    [.Lamed, .Vav]
  ]
theorem v0_269_pair : verseCount .Hebrew v0_269 = 26 ∧ verseTotal .Hebrew v0_269 = 934 := ⟨rfl, rfl⟩

/-- Job 12:12 (Pym 24, 1535). -/
def v0_270 : VerseOf .Hebrew := [
    [.Bet, .Yod, .Shin, .Yod, .Shin, .Yod, .MemFinal],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Alef, .Resh, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_270_pair : verseCount .Hebrew v0_270 = 24 ∧ verseTotal .Hebrew v0_270 = 1535 := ⟨rfl, rfl⟩

/-- Job 12:13 (Pym 24, 1081). -/
def v0_271 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav],
    [.Het, .Kaf, .Mem, .He],
    [.Vav, .Gimel, .Bet, .Vav, .Resh, .He],
    [.Lamed, .Vav],
    [.Ayin, .Tsadi, .He],
    [.Vav, .Tav, .Bet, .Vav, .Nun, .He]
  ]
theorem v0_271_pair : verseCount .Hebrew v0_271 = 24 ∧ verseTotal .Hebrew v0_271 = 1081 := ⟨rfl, rfl⟩

/-- Job 12:14 (Pym 30, 1659). -/
def v0_272 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .He, .Resh, .Vav, .Samekh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Nun, .He],
    [.Yod, .Samekh, .Gimel, .Resh],
    [.Ayin, .Lamed],
    [.Alef, .Yod, .Shin],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Pe, .Tav, .Het]
  ]
theorem v0_272_pair : verseCount .Hebrew v0_272 = 30 ∧ verseTotal .Hebrew v0_272 = 1659 := ⟨rfl, rfl⟩

/-- Job 12:15 (Pym 30, 1653). -/
def v0_273 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Ayin, .Tsadi, .Resh],
    [.Bet, .Mem, .Yod, .MemFinal],
    [.Vav, .Yod, .Bet, .Shin, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .Het, .MemFinal],
    [.Vav, .Yod, .He, .Pe, .Kaf, .Vav],
    [.Alef, .Resh, .TsadiFinal]
  ]
theorem v0_273_pair : verseCount .Hebrew v0_273 = 30 ∧ verseTotal .Hebrew v0_273 = 1653 := ⟨rfl, rfl⟩

/-- Job 12:16 (Pym 21, 1616). -/
def v0_274 : VerseOf .Hebrew := [
    [.Ayin, .Mem, .Vav],
    [.Ayin, .Zayin],
    [.Vav, .Tav, .Vav, .Shin, .Yod, .He],
    [.Lamed, .Vav],
    [.Shin, .Gimel, .Gimel],
    [.Vav, .Mem, .Shin, .Gimel, .He]
  ]
theorem v0_274_pair : verseCount .Hebrew v0_274 = 21 ∧ verseTotal .Hebrew v0_274 = 1616 := ⟨rfl, rfl⟩

/-- Job 12:17 (Pym 26, 1224). -/
def v0_275 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Lamed, .Yod, .KafFinal],
    [.Yod, .Vav, .Ayin, .Tsadi, .Yod, .MemFinal],
    [.Shin, .Vav, .Lamed, .Lamed],
    [.Vav, .Shin, .Pe, .Tet, .Yod, .MemFinal],
    [.Yod, .He, .Vav, .Lamed, .Lamed]
  ]
theorem v0_275_pair : verseCount .Hebrew v0_275 = 26 ∧ verseTotal .Hebrew v0_275 = 1224 := ⟨rfl, rfl⟩

/-- Job 12:18 (Pym 28, 1972). -/
def v0_276 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Samekh, .Resh],
    [.Mem, .Lamed, .Kaf, .Yod, .MemFinal],
    [.Pe, .Tav, .Het],
    [.Vav, .Yod, .Alef, .Samekh, .Resh],
    [.Alef, .Zayin, .Vav, .Resh],
    [.Bet, .Mem, .Tav, .Nun, .Yod, .He, .MemFinal]
  ]
theorem v0_276_pair : verseCount .Hebrew v0_276 = 28 ∧ verseTotal .Hebrew v0_276 = 1972 := ⟨rfl, rfl⟩

/-- Job 12:19 (Pym 24, 1284). -/
def v0_277 : VerseOf .Hebrew := [
    [.Mem, .Vav, .Lamed, .Yod, .KafFinal],
    [.Kaf, .He, .Nun, .Yod, .MemFinal],
    [.Shin, .Vav, .Lamed, .Lamed],
    [.Vav, .Alef, .Tav, .Nun, .Yod, .MemFinal],
    [.Yod, .Samekh, .Lamed, .PeFinal]
  ]
theorem v0_277_pair : verseCount .Hebrew v0_277 = 24 ∧ verseTotal .Hebrew v0_277 = 1284 := ⟨rfl, rfl⟩

/-- Job 12:20 (Pym 26, 1366). -/
def v0_278 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Yod, .Resh],
    [.Shin, .Pe, .He],
    [.Lamed, .Nun, .Alef, .Mem, .Nun, .Yod, .MemFinal],
    [.Vav, .Tet, .Ayin, .MemFinal],
    [.Zayin, .Qof, .Nun, .Yod, .MemFinal],
    [.Yod, .Qof, .Het]
  ]
theorem v0_278_pair : verseCount .Hebrew v0_278 = 26 ∧ verseTotal .Hebrew v0_278 = 1366 := ⟨rfl, rfl⟩

/-- Job 12:21 (Pym 29, 1234). -/
def v0_279 : VerseOf .Hebrew := [
    [.Shin, .Vav, .Pe, .KafFinal],
    [.Bet, .Vav, .Zayin],
    [.Ayin, .Lamed],
    [.Nun, .Dalet, .Yod, .Bet, .Yod, .MemFinal],
    [.Vav, .Mem, .Zayin, .Yod, .Het],
    [.Alef, .Pe, .Yod, .Qof, .Yod, .MemFinal],
    [.Resh, .Pe, .He]
  ]
theorem v0_279_pair : verseCount .Hebrew v0_279 = 29 ∧ verseTotal .Hebrew v0_279 = 1234 := ⟨rfl, rfl⟩

/-- Job 12:22 (Pym 28, 2032). -/
def v0_280 : VerseOf .Hebrew := [
    [.Mem, .Gimel, .Lamed, .He],
    [.Ayin, .Mem, .Qof, .Vav, .Tav],
    [.Mem, .Nun, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Yod, .Tsadi, .Alef],
    [.Lamed, .Alef, .Vav, .Resh],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_280_pair : verseCount .Hebrew v0_280 = 28 ∧ verseTotal .Hebrew v0_280 = 2032 := ⟨rfl, rfl⟩

/-- Job 12:23 (Pym 29, 1026). -/
def v0_281 : VerseOf .Hebrew := [
    [.Mem, .Shin, .Gimel, .Yod, .Alef],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Alef, .Bet, .Dalet, .MemFinal],
    [.Shin, .Tet, .Het],
    [.Lamed, .Gimel, .Vav, .Yod, .MemFinal],
    [.Vav, .Yod, .Nun, .Het, .MemFinal]
  ]
theorem v0_281_pair : verseCount .Hebrew v0_281 = 29 ∧ verseTotal .Hebrew v0_281 = 1026 := ⟨rfl, rfl⟩

/-- Job 12:24 (Pym 30, 2453). -/
def v0_282 : VerseOf .Hebrew := [
    [.Mem, .Samekh, .Yod, .Resh],
    [.Lamed, .Bet],
    [.Resh, .Alef, .Shin, .Yod],
    [.Ayin, .MemFinal],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Yod, .Tav, .Ayin, .MemFinal],
    [.Bet, .Tav, .He, .Vav],
    [.Lamed, .Alef],
    [.Dalet, .Resh, .KafFinal]
  ]
theorem v0_282_pair : verseCount .Hebrew v0_282 = 30 ∧ verseTotal .Hebrew v0_282 = 2453 := ⟨rfl, rfl⟩

/-- Job 12:25 (Pym 24, 2300). -/
def v0_283 : VerseOf .Hebrew := [
    [.Yod, .Mem, .Shin, .Shin, .Vav],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Vav, .Resh],
    [.Vav, .Yod, .Tav, .Ayin, .MemFinal],
    [.Kaf, .Shin, .Kaf, .Vav, .Resh]
  ]
theorem v0_283_pair : verseCount .Hebrew v0_283 = 24 ∧ verseTotal .Hebrew v0_283 = 2300 := ⟨rfl, rfl⟩

/-- Job 13:1 (Pym 26, 1827). -/
def v0_284 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Kaf, .Lamed],
    [.Resh, .Alef, .Tav, .He],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Shin, .Mem, .Ayin, .He],
    [.Alef, .Zayin, .Nun, .Yod],
    [.Vav, .Tav, .Bet, .NunFinal],
    [.Lamed, .He]
  ]
theorem v0_284_pair : verseCount .Hebrew v0_284 = 26 ∧ verseTotal .Hebrew v0_284 = 1827 := ⟨rfl, rfl⟩

/-- Job 13:2 (Pym 28, 1524). -/
def v0_285 : VerseOf .Hebrew := [
    [.Kaf, .Dalet, .Ayin, .Tav, .Kaf, .MemFinal],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Nun, .Pe, .Lamed],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Mem, .Kaf, .MemFinal]
  ]
theorem v0_285_pair : verseCount .Hebrew v0_285 = 28 ∧ verseTotal .Hebrew v0_285 = 1524 := ⟨rfl, rfl⟩

/-- Job 13:3 (Pym 29, 976). -/
def v0_286 : VerseOf .Hebrew := [
    [.Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Vav, .Kaf, .Het],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Alef, .Het, .Pe, .TsadiFinal]
  ]
theorem v0_286_pair : verseCount .Hebrew v0_286 = 29 ∧ verseTotal .Hebrew v0_286 = 976 := ⟨rfl, rfl⟩

/-- Job 13:4 (Pym 26, 1715). -/
def v0_287 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.Alef, .Tav, .MemFinal],
    [.Tet, .Pe, .Lamed, .Yod],
    [.Shin, .Qof, .Resh],
    [.Resh, .Pe, .Alef, .Yod],
    [.Alef, .Lamed, .Lamed],
    [.Kaf, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_287_pair : verseCount .Hebrew v0_287 = 26 ∧ verseTotal .Hebrew v0_287 = 1715 := ⟨rfl, rfl⟩

/-- Job 13:5 (Pym 28, 2611). -/
def v0_288 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.He, .Het, .Resh, .Shin],
    [.Tav, .Het, .Resh, .Yod, .Shin, .Vav, .NunFinal],
    [.Vav, .Tav, .He, .Yod],
    [.Lamed, .Kaf, .MemFinal],
    [.Lamed, .Het, .Kaf, .Mem, .He]
  ]
theorem v0_288_pair : verseCount .Hebrew v0_288 = 28 ∧ verseTotal .Hebrew v0_288 = 2611 := ⟨rfl, rfl⟩

/-- Job 13:6 (Pym 27, 3138). -/
def v0_289 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Nun, .Alef],
    [.Tav, .Vav, .Kaf, .Het, .Tav, .Yod],
    [.Vav, .Resh, .Bet, .Vav, .Tav],
    [.Shin, .Pe, .Tav, .Yod],
    [.He, .Qof, .Shin, .Yod, .Bet, .Vav]
  ]
theorem v0_289_pair : verseCount .Hebrew v0_289 = 27 ∧ verseTotal .Hebrew v0_289 = 3138 := ⟨rfl, rfl⟩

/-- Job 13:7 (Pym 25, 1698). -/
def v0_290 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef, .Lamed],
    [.Tav, .Dalet, .Bet, .Resh, .Vav],
    [.Ayin, .Vav, .Lamed, .He],
    [.Vav, .Lamed, .Vav],
    [.Tav, .Dalet, .Bet, .Resh, .Vav],
    [.Resh, .Mem, .Yod, .He]
  ]
theorem v0_290_pair : verseCount .Hebrew v0_290 = 25 ∧ verseTotal .Hebrew v0_290 = 1698 := ⟨rfl, rfl⟩

/-- Job 13:8 (Pym 21, 1678). -/
def v0_291 : VerseOf .Hebrew := [
    [.He, .Pe, .Nun, .Yod, .Vav],
    [.Tav, .Shin, .Alef, .Vav, .NunFinal],
    [.Alef, .MemFinal],
    [.Lamed, .Alef, .Lamed],
    [.Tav, .Resh, .Yod, .Bet, .Vav, .NunFinal]
  ]
theorem v0_291_pair : verseCount .Hebrew v0_291 = 21 ∧ verseTotal .Hebrew v0_291 = 1678 := ⟨rfl, rfl⟩

/-- Job 13:9 (Pym 32, 2535). -/
def v0_292 : VerseOf .Hebrew := [
    [.He, .Tet, .Vav, .Bet],
    [.Kaf, .Yod],
    [.Yod, .Het, .Qof, .Resh],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Kaf, .He, .Tav, .Lamed],
    [.Bet, .Alef, .Nun, .Vav, .Shin],
    [.Tav, .He, .Tav, .Lamed, .Vav],
    [.Bet, .Vav]
  ]
theorem v0_292_pair : verseCount .Hebrew v0_292 = 32 ∧ verseTotal .Hebrew v0_292 = 2535 := ⟨rfl, rfl⟩

/-- Job 13:10 (Pym 28, 2194). -/
def v0_293 : VerseOf .Hebrew := [
    [.He, .Vav, .Kaf, .Het],
    [.Yod, .Vav, .Kaf, .Yod, .Het],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Alef, .MemFinal],
    [.Bet, .Samekh, .Tav, .Resh],
    [.Pe, .Nun, .Yod, .MemFinal],
    [.Tav, .Shin, .Alef, .Vav, .NunFinal]
  ]
theorem v0_293_pair : verseCount .Hebrew v0_293 = 28 ∧ verseTotal .Hebrew v0_293 = 2194 := ⟨rfl, rfl⟩

/-- Job 13:11 (Pym 28, 2470). -/
def v0_294 : VerseOf .Hebrew := [
    [.He, .Lamed, .Alef],
    [.Shin, .Alef, .Tav, .Vav],
    [.Tav, .Bet, .Ayin, .Tav],
    [.Alef, .Tav, .Kaf, .MemFinal],
    [.Vav, .Pe, .Het, .Dalet, .Vav],
    [.Yod, .Pe, .Lamed],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_294_pair : verseCount .Hebrew v0_294 = 28 ∧ verseTotal .Hebrew v0_294 = 2470 := ⟨rfl, rfl⟩

/-- Job 13:12 (Pym 26, 1376). -/
def v0_295 : VerseOf .Hebrew := [
    [.Zayin, .Kaf, .Resh, .Nun, .Yod, .Kaf, .MemFinal],
    [.Mem, .Shin, .Lamed, .Yod],
    [.Alef, .Pe, .Resh],
    [.Lamed, .Gimel, .Bet, .Yod],
    [.Het, .Mem, .Resh],
    [.Gimel, .Bet, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_295_pair : verseCount .Hebrew v0_295 = 26 ∧ verseTotal .Hebrew v0_295 = 1376 := ⟨rfl, rfl⟩

/-- Job 13:13 (Pym 29, 1391). -/
def v0_296 : VerseOf .Hebrew := [
    [.He, .Het, .Resh, .Yod, .Shin, .Vav],
    [.Mem, .Mem, .Nun, .Yod],
    [.Vav, .Alef, .Dalet, .Bet, .Resh, .He],
    [.Alef, .Nun, .Yod],
    [.Vav, .Yod, .Ayin, .Bet, .Resh],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .He]
  ]
theorem v0_296_pair : verseCount .Hebrew v0_296 = 29 ∧ verseTotal .Hebrew v0_296 = 1391 := ⟨rfl, rfl⟩

/-- Job 13:14 (Pym 28, 2230). -/
def v0_297 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Mem, .He],
    [.Alef, .Shin, .Alef],
    [.Bet, .Shin, .Resh, .Yod],
    [.Bet, .Shin, .Nun, .Yod],
    [.Vav, .Nun, .Pe, .Shin, .Yod],
    [.Alef, .Shin, .Yod, .MemFinal],
    [.Bet, .Kaf, .Pe, .Yod]
  ]
theorem v0_297_pair : verseCount .Hebrew v0_297 = 28 ∧ verseTotal .Hebrew v0_297 = 2230 := ⟨rfl, rfl⟩

/-- Job 13:15 (Pym 31, 821). -/
def v0_298 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Yod, .Qof, .Tet, .Lamed, .Nun, .Yod],
    [.Lamed, .Alef],
    [.Alef, .Yod, .Het, .Lamed],
    [.Alef, .KafFinal],
    [.Dalet, .Resh, .Kaf, .Yod],
    [.Alef, .Lamed],
    [.Pe, .Nun, .Yod, .Vav],
    [.Alef, .Vav, .Kaf, .Yod, .Het]
  ]
theorem v0_298_pair : verseCount .Hebrew v0_298 = 31 ∧ verseTotal .Hebrew v0_298 = 821 := ⟨rfl, rfl⟩

/-- Job 13:16 (Pym 29, 910). -/
def v0_299 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod],
    [.Lamed, .Yod, .Shin, .Vav, .Ayin, .He],
    [.Kaf, .Yod],
    [.Lamed, .Alef],
    [.Lamed, .Pe, .Nun, .Yod, .Vav],
    [.Het, .Nun, .PeFinal],
    [.Yod, .Bet, .Vav, .Alef]
  ]
theorem v0_299_pair : verseCount .Hebrew v0_299 = 29 ∧ verseTotal .Hebrew v0_299 = 910 := ⟨rfl, rfl⟩

/-- Job 13:17 (Pym 25, 1873). -/
def v0_300 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Vav],
    [.Shin, .Mem, .Vav, .Ayin],
    [.Mem, .Lamed, .Tav, .Yod],
    [.Vav, .Alef, .Het, .Vav, .Tav, .Yod],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Kaf, .MemFinal]
  ]
theorem v0_300_pair : verseCount .Hebrew v0_300 = 25 ∧ verseTotal .Hebrew v0_300 = 1873 := ⟨rfl, rfl⟩

/-- Job 13:18 (Pym 28, 2020). -/
def v0_301 : VerseOf .Hebrew := [
    [.He, .Nun, .He],
    [.Nun, .Alef],
    [.Ayin, .Resh, .Kaf, .Tav, .Yod],
    [.Mem, .Shin, .Pe, .Tet],
    [.Yod, .Dalet, .Ayin, .Tav, .Yod],
    [.Kaf, .Yod],
    [.Alef, .Nun, .Yod],
    [.Alef, .Tsadi, .Dalet, .Qof]
  ]
theorem v0_301_pair : verseCount .Hebrew v0_301 = 28 ∧ verseTotal .Hebrew v0_301 = 2020 := ⟨rfl, rfl⟩

/-- Job 13:19 (Pym 28, 1518). -/
def v0_302 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Yod, .Resh, .Yod, .Bet],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Alef, .Het, .Resh, .Yod, .Shin],
    [.Vav, .Alef, .Gimel, .Vav, .Ayin]
  ]
theorem v0_302_pair : verseCount .Hebrew v0_302 = 28 ∧ verseTotal .Hebrew v0_302 = 1518 := ⟨rfl, rfl⟩

/-- Job 13:20 (Pym 28, 2596). -/
def v0_303 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Shin, .Tav, .Yod, .MemFinal],
    [.Alef, .Lamed],
    [.Tav, .Ayin, .Shin],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Alef, .Zayin],
    [.Mem, .Pe, .Nun, .Yod, .KafFinal],
    [.Lamed, .Alef],
    [.Alef, .Samekh, .Tav, .Resh]
  ]
theorem v0_303_pair : verseCount .Hebrew v0_303 = 28 ∧ verseTotal .Hebrew v0_303 = 2596 := ⟨rfl, rfl⟩

/-- Job 13:21 (Pym 24, 2013). -/
def v0_304 : VerseOf .Hebrew := [
    [.Kaf, .Pe, .KafFinal],
    [.Mem, .Ayin, .Lamed, .Yod],
    [.He, .Resh, .Het, .Qof],
    [.Vav, .Alef, .Mem, .Tav, .KafFinal],
    [.Alef, .Lamed],
    [.Tav, .Bet, .Ayin, .Tav, .Nun, .Yod]
  ]
theorem v0_304_pair : verseCount .Hebrew v0_304 = 24 ∧ verseTotal .Hebrew v0_304 = 2013 := ⟨rfl, rfl⟩

/-- Job 13:22 (Pym 26, 1117). -/
def v0_305 : VerseOf .Hebrew := [
    [.Vav, .Qof, .Resh, .Alef],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Nun, .He],
    [.Alef, .Vav],
    [.Alef, .Dalet, .Bet, .Resh],
    [.Vav, .He, .Shin, .Yod, .Bet, .Nun, .Yod]
  ]
theorem v0_305_pair : verseCount .Hebrew v0_305 = 26 ∧ verseTotal .Hebrew v0_305 = 1117 := ⟨rfl, rfl⟩

/-- Job 13:23 (Pym 32, 2110). -/
def v0_306 : VerseOf .Hebrew := [
    [.Kaf, .Mem, .He],
    [.Lamed, .Yod],
    [.Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Vav, .Het, .Tet, .Alef, .Vav, .Tav],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Vav, .Het, .Tet, .Alef, .Tav, .Yod],
    [.He, .Dalet, .Yod, .Ayin, .Nun, .Yod]
  ]
theorem v0_306_pair : verseCount .Hebrew v0_306 = 32 ∧ verseTotal .Hebrew v0_306 = 2110 := ⟨rfl, rfl⟩

/-- Job 13:24 (Pym 26, 2180). -/
def v0_307 : VerseOf .Hebrew := [
    [.Lamed, .Mem, .He],
    [.Pe, .Nun, .Yod, .KafFinal],
    [.Tav, .Samekh, .Tav, .Yod, .Resh],
    [.Vav, .Tav, .Het, .Shin, .Bet, .Nun, .Yod],
    [.Lamed, .Alef, .Vav, .Yod, .Bet],
    [.Lamed, .KafFinal]
  ]
theorem v0_307_pair : verseCount .Hebrew v0_307 = 26 ∧ verseTotal .Hebrew v0_307 = 2180 := ⟨rfl, rfl⟩

/-- Job 13:25 (Pym 24, 2813). -/
def v0_308 : VerseOf .Hebrew := [
    [.He, .Ayin, .Lamed, .He],
    [.Nun, .Dalet, .PeFinal],
    [.Tav, .Ayin, .Resh, .Vav, .TsadiFinal],
    [.Vav, .Alef, .Tav],
    [.Qof, .Shin],
    [.Yod, .Bet, .Shin],
    [.Tav, .Resh, .Dalet, .PeFinal]
  ]
theorem v0_308_pair : verseCount .Hebrew v0_308 = 24 ∧ verseTotal .Hebrew v0_308 = 2813 := ⟨rfl, rfl⟩

/-- Job 13:26 (Pym 32, 3658). -/
def v0_309 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Kaf, .Tav, .Bet],
    [.Ayin, .Lamed, .Yod],
    [.Mem, .Resh, .Resh, .Vav, .Tav],
    [.Vav, .Tav, .Vav, .Resh, .Yod, .Shin, .Nun, .Yod],
    [.Ayin, .Vav, .Nun, .Vav, .Tav],
    [.Nun, .Ayin, .Vav, .Resh, .Yod]
  ]
theorem v0_309_pair : verseCount .Hebrew v0_309 = 32 ∧ verseTotal .Hebrew v0_309 = 3658 := ⟨rfl, rfl⟩

/-- Job 13:27 (Pym 40, 4748). -/
def v0_310 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Shin, .MemFinal],
    [.Bet, .Samekh, .Dalet],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Vav, .Tav, .Shin, .Mem, .Vav, .Resh],
    [.Kaf, .Lamed],
    [.Alef, .Resh, .Het, .Vav, .Tav, .Yod],
    [.Ayin, .Lamed],
    [.Shin, .Resh, .Shin, .Yod],
    [.Resh, .Gimel, .Lamed, .Yod],
    [.Tav, .Tav, .Het, .Qof, .He]
  ]
theorem v0_310_pair : verseCount .Hebrew v0_310 = 40 ∧ verseTotal .Hebrew v0_310 = 4748 := ⟨rfl, rfl⟩

/-- Job 13:28 (Pym 22, 843). -/
def v0_311 : VerseOf .Hebrew := [
    [.Vav, .He, .Vav, .Alef],
    [.Kaf, .Resh, .Qof, .Bet],
    [.Yod, .Bet, .Lamed, .He],
    [.Kaf, .Bet, .Gimel, .Dalet],
    [.Alef, .Kaf, .Lamed, .Vav],
    [.Ayin, .Shin]
  ]
theorem v0_311_pair : verseCount .Hebrew v0_311 = 22 ∧ verseTotal .Hebrew v0_311 = 843 := ⟨rfl, rfl⟩

/-- Job 14:1 (Pym 24, 1479). -/
def v0_312 : VerseOf .Hebrew := [
    [.Alef, .Dalet, .MemFinal],
    [.Yod, .Lamed, .Vav, .Dalet],
    [.Alef, .Shin, .He],
    [.Qof, .Tsadi, .Resh],
    [.Yod, .Mem, .Yod, .MemFinal],
    [.Vav, .Shin, .Bet, .Ayin],
    [.Resh, .Gimel, .Zayin]
  ]
theorem v0_312_pair : verseCount .Hebrew v0_312 = 24 ∧ verseTotal .Hebrew v0_312 = 1479 := ⟨rfl, rfl⟩

/-- Job 14:2 (Pym 27, 930). -/
def v0_313 : VerseOf .Hebrew := [
    [.Kaf, .Tsadi, .Yod, .TsadiFinal],
    [.Yod, .Tsadi, .Alef],
    [.Vav, .Yod, .Mem, .Lamed],
    [.Vav, .Yod, .Bet, .Resh, .Het],
    [.Kaf, .Tsadi, .Lamed],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Mem, .Vav, .Dalet]
  ]
theorem v0_313_pair : verseCount .Hebrew v0_313 = 27 ∧ verseTotal .Hebrew v0_313 = 930 := ⟨rfl, rfl⟩

/-- Job 14:3 (Pym 30, 2322). -/
def v0_314 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Ayin, .Lamed],
    [.Zayin, .He],
    [.Pe, .Qof, .Het, .Tav],
    [.Ayin, .Yod, .Nun, .KafFinal],
    [.Vav, .Alef, .Tav, .Yod],
    [.Tav, .Bet, .Yod, .Alef],
    [.Bet, .Mem, .Shin, .Pe, .Tet],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_314_pair : verseCount .Hebrew v0_314 = 30 ∧ verseTotal .Hebrew v0_314 = 2322 := ⟨rfl, rfl⟩

/-- Job 14:4 (Pym 18, 864). -/
def v0_315 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Tet, .He, .Vav, .Resh],
    [.Mem, .Tet, .Mem, .Alef],
    [.Lamed, .Alef],
    [.Alef, .Het, .Dalet]
  ]
theorem v0_315_pair : verseCount .Hebrew v0_315 = 18 ∧ verseTotal .Hebrew v0_315 = 864 := ⟨rfl, rfl⟩

/-- Job 14:5 (Pym 39, 2809). -/
def v0_316 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Het, .Resh, .Vav, .Tsadi, .Yod, .MemFinal],
    [.Yod, .Mem, .Yod, .Vav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Het, .Dalet, .Shin, .Yod, .Vav],
    [.Alef, .Tav, .KafFinal],
    [.Het, .Qof, .Vav],
    [.Ayin, .Shin, .Yod, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Bet, .Vav, .Resh]
  ]
theorem v0_316_pair : verseCount .Hebrew v0_316 = 39 ∧ verseTotal .Hebrew v0_316 = 2809 := ⟨rfl, rfl⟩

/-- Job 14:6 (Pym 28, 1580). -/
def v0_317 : VerseOf .Hebrew := [
    [.Shin, .Ayin, .He],
    [.Mem, .Ayin, .Lamed, .Yod, .Vav],
    [.Vav, .Yod, .Het, .Dalet, .Lamed],
    [.Ayin, .Dalet],
    [.Yod, .Resh, .Tsadi, .He],
    [.Kaf, .Shin, .Kaf, .Yod, .Resh],
    [.Yod, .Vav, .Mem, .Vav]
  ]
theorem v0_317_pair : verseCount .Hebrew v0_317 = 28 ∧ verseTotal .Hebrew v0_317 = 1580 := ⟨rfl, rfl⟩

/-- Job 14:7 (Pym 38, 2981). -/
def v0_318 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Shin],
    [.Lamed, .Ayin, .TsadiFinal],
    [.Tav, .Qof, .Vav, .He],
    [.Alef, .MemFinal],
    [.Yod, .Kaf, .Resh, .Tav],
    [.Vav, .Ayin, .Vav, .Dalet],
    [.Yod, .Het, .Lamed, .Yod, .PeFinal],
    [.Vav, .Yod, .Nun, .Qof, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Tav, .Het, .Dalet, .Lamed]
  ]
theorem v0_318_pair : verseCount .Hebrew v0_318 = 38 ∧ verseTotal .Hebrew v0_318 = 2981 := ⟨rfl, rfl⟩

/-- Job 14:8 (Pym 28, 2217). -/
def v0_319 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Zayin, .Qof, .Yod, .NunFinal],
    [.Bet, .Alef, .Resh, .TsadiFinal],
    [.Shin, .Resh, .Shin, .Vav],
    [.Vav, .Bet, .Ayin, .Pe, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Gimel, .Zayin, .Ayin, .Vav]
  ]
theorem v0_319_pair : verseCount .Hebrew v0_319 = 28 ∧ verseTotal .Hebrew v0_319 = 2217 := ⟨rfl, rfl⟩

/-- Job 14:9 (Pym 25, 1622). -/
def v0_320 : VerseOf .Hebrew := [
    [.Mem, .Resh, .Yod, .Het],
    [.Mem, .Yod, .MemFinal],
    [.Yod, .Pe, .Resh, .Het],
    [.Vav, .Ayin, .Shin, .He],
    [.Qof, .Tsadi, .Yod, .Resh],
    [.Kaf, .Mem, .Vav],
    [.Nun, .Tet, .Ayin]
  ]
theorem v0_320_pair : verseCount .Hebrew v0_320 = 25 ∧ verseTotal .Hebrew v0_320 = 1622 := ⟨rfl, rfl⟩

/-- Job 14:10 (Pym 25, 1184). -/
def v0_321 : VerseOf .Hebrew := [
    [.Vav, .Gimel, .Bet, .Resh],
    [.Yod, .Mem, .Vav, .Tav],
    [.Vav, .Yod, .Het, .Lamed, .Shin],
    [.Vav, .Yod, .Gimel, .Vav, .Ayin],
    [.Alef, .Dalet, .MemFinal],
    [.Vav, .Alef, .Yod, .Vav]
  ]
theorem v0_321_pair : verseCount .Hebrew v0_321 = 25 ∧ verseTotal .Hebrew v0_321 = 1184 := ⟨rfl, rfl⟩

/-- Job 14:11 (Pym 24, 1083). -/
def v0_322 : VerseOf .Hebrew := [
    [.Alef, .Zayin, .Lamed, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Mem, .Nun, .Yod],
    [.Yod, .MemFinal],
    [.Vav, .Nun, .He, .Resh],
    [.Yod, .Het, .Resh, .Bet],
    [.Vav, .Yod, .Bet, .Shin]
  ]
theorem v0_322_pair : verseCount .Hebrew v0_322 = 24 ∧ verseTotal .Hebrew v0_322 = 1083 := ⟨rfl, rfl⟩

/-- Job 14:12 (Pym 43, 3138). -/
def v0_323 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Yod, .Shin],
    [.Shin, .Kaf, .Bet],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Ayin, .Dalet],
    [.Bet, .Lamed, .Tav, .Yod],
    [.Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Qof, .Yod, .Tsadi, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Ayin, .Resh, .Vav],
    [.Mem, .Shin, .Nun, .Tav, .MemFinal]
  ]
theorem v0_323_pair : verseCount .Hebrew v0_323 = 43 ∧ verseTotal .Hebrew v0_323 = 3138 := ⟨rfl, rfl⟩

/-- Job 14:13 (Pym 46, 5093). -/
def v0_324 : VerseOf .Hebrew := [
    [.Mem, .Yod],
    [.Yod, .Tav, .NunFinal],
    [.Bet, .Shin, .Alef, .Vav, .Lamed],
    [.Tav, .Tsadi, .Pe, .Nun, .Nun, .Yod],
    [.Tav, .Samekh, .Tav, .Yod, .Resh, .Nun, .Yod],
    [.Ayin, .Dalet],
    [.Shin, .Vav, .Bet],
    [.Alef, .Pe, .KafFinal],
    [.Tav, .Shin, .Yod, .Tav],
    [.Lamed, .Yod],
    [.Het, .Qof],
    [.Vav, .Tav, .Zayin, .Kaf, .Resh, .Nun, .Yod]
  ]
theorem v0_324_pair : verseCount .Hebrew v0_324 = 46 ∧ verseTotal .Hebrew v0_324 = 5093 := ⟨rfl, rfl⟩

/-- Job 14:14 (Pym 38, 1623). -/
def v0_325 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Yod, .Mem, .Vav, .Tav],
    [.Gimel, .Bet, .Resh],
    [.He, .Yod, .Het, .Yod, .He],
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Tsadi, .Bet, .Alef, .Yod],
    [.Alef, .Yod, .Het, .Lamed],
    [.Ayin, .Dalet],
    [.Bet, .Vav, .Alef],
    [.Het, .Lamed, .Yod, .Pe, .Tav, .Yod]
  ]
theorem v0_325_pair : verseCount .Hebrew v0_325 = 38 ∧ verseTotal .Hebrew v0_325 = 1623 := ⟨rfl, rfl⟩

/-- Job 14:15 (Pym 26, 1978). -/
def v0_326 : VerseOf .Hebrew := [
    [.Tav, .Qof, .Resh, .Alef],
    [.Vav, .Alef, .Nun, .Kaf, .Yod],
    [.Alef, .Ayin, .Nun, .KafFinal],
    [.Lamed, .Mem, .Ayin, .Shin, .He],
    [.Yod, .Dalet, .Yod, .KafFinal],
    [.Tav, .Kaf, .Samekh, .PeFinal]
  ]
theorem v0_326_pair : verseCount .Hebrew v0_326 = 26 ∧ verseTotal .Hebrew v0_326 = 1978 := ⟨rfl, rfl⟩

/-- Job 14:16 (Pym 28, 2930). -/
def v0_327 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Tav, .He],
    [.Tsadi, .Ayin, .Dalet, .Yod],
    [.Tav, .Samekh, .Pe, .Vav, .Resh],
    [.Lamed, .Alef],
    [.Tav, .Shin, .Mem, .Vav, .Resh],
    [.Ayin, .Lamed],
    [.Het, .Tet, .Alef, .Tav, .Yod]
  ]
theorem v0_327_pair : verseCount .Hebrew v0_327 = 28 ∧ verseTotal .Hebrew v0_327 = 2930 := ⟨rfl, rfl⟩

/-- Job 14:17 (Pym 23, 2167). -/
def v0_328 : VerseOf .Hebrew := [
    [.Het, .Tav, .MemFinal],
    [.Bet, .Tsadi, .Resh, .Vav, .Resh],
    [.Pe, .Shin, .Ayin, .Yod],
    [.Vav, .Tav, .Tet, .Pe, .Lamed],
    [.Ayin, .Lamed],
    [.Ayin, .Vav, .Nun, .Yod]
  ]
theorem v0_328_pair : verseCount .Hebrew v0_328 = 23 ∧ verseTotal .Hebrew v0_328 = 2167 := ⟨rfl, rfl⟩

/-- Job 14:18 (Pym 28, 1610). -/
def v0_329 : VerseOf .Hebrew := [
    [.Vav, .Alef, .Vav, .Lamed, .MemFinal],
    [.He, .Resh],
    [.Nun, .Vav, .Pe, .Lamed],
    [.Yod, .Bet, .Vav, .Lamed],
    [.Vav, .Tsadi, .Vav, .Resh],
    [.Yod, .Ayin, .Tav, .Qof],
    [.Mem, .Mem, .Qof, .Mem, .Vav]
  ]
theorem v0_329_pair : verseCount .Hebrew v0_329 = 28 ∧ verseTotal .Hebrew v0_329 = 1610 := ⟨rfl, rfl⟩

/-- Job 14:19 (Pym 42, 3891). -/
def v0_330 : VerseOf .Hebrew := [
    [.Alef, .Bet, .Nun, .Yod, .MemFinal],
    [.Shin, .Het, .Qof, .Vav],
    [.Mem, .Yod, .MemFinal],
    [.Tav, .Shin, .Tet, .PeFinal],
    [.Samekh, .Pe, .Yod, .Het, .Yod, .He],
    [.Ayin, .Pe, .Resh],
    [.Alef, .Resh, .TsadiFinal],
    [.Vav, .Tav, .Qof, .Vav, .Tav],
    [.Alef, .Nun, .Vav, .Shin],
    [.He, .Alef, .Bet, .Dalet, .Tav]
  ]
theorem v0_330_pair : verseCount .Hebrew v0_330 = 42 ∧ verseTotal .Hebrew v0_330 = 3891 := ⟨rfl, rfl⟩

/-- Job 14:20 (Pym 30, 2536). -/
def v0_331 : VerseOf .Hebrew := [
    [.Tav, .Tav, .Qof, .Pe, .He, .Vav],
    [.Lamed, .Nun, .Tsadi, .Het],
    [.Vav, .Yod, .He, .Lamed, .KafFinal],
    [.Mem, .Shin, .Nun, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Vav, .Tav, .Shin, .Lamed, .Het, .He, .Vav]
  ]
theorem v0_331_pair : verseCount .Hebrew v0_331 = 30 ∧ verseTotal .Hebrew v0_331 = 2536 := ⟨rfl, rfl⟩

/-- Job 14:21 (Pym 31, 798). -/
def v0_332 : VerseOf .Hebrew := [
    [.Yod, .Kaf, .Bet, .Dalet, .Vav],
    [.Bet, .Nun, .Yod, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Dalet, .Ayin],
    [.Vav, .Yod, .Tsadi, .Ayin, .Resh, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Bet, .Yod, .NunFinal],
    [.Lamed, .Mem, .Vav]
  ]
theorem v0_332_pair : verseCount .Hebrew v0_332 = 31 ∧ verseTotal .Hebrew v0_332 = 798 := ⟨rfl, rfl⟩

/-- Job 14:22 (Pym 27, 1669). -/
def v0_333 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Bet, .Shin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Yod, .Kaf, .Alef, .Bet],
    [.Vav, .Nun, .Pe, .Shin, .Vav],
    [.Ayin, .Lamed, .Yod, .Vav],
    [.Tav, .Alef, .Bet, .Lamed]
  ]
theorem v0_333_pair : verseCount .Hebrew v0_333 = 27 ∧ verseTotal .Hebrew v0_333 = 1669 := ⟨rfl, rfl⟩

/-- Job 15:1 (Pym 20, 1036). -/
def v0_334 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Lamed, .Yod, .Pe, .Zayin],
    [.He, .Tav, .Yod, .Mem, .Nun, .Yod],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_334_pair : verseCount .Hebrew v0_334 = 20 ∧ verseTotal .Hebrew v0_334 = 1036 := ⟨rfl, rfl⟩

/-- Job 15:2 (Pym 27, 1204). -/
def v0_335 : VerseOf .Hebrew := [
    [.He, .Het, .Kaf, .MemFinal],
    [.Yod, .Ayin, .Nun, .He],
    [.Dalet, .Ayin, .Tav],
    [.Resh, .Vav, .Het],
    [.Vav, .Yod, .Mem, .Lamed, .Alef],
    [.Qof, .Dalet, .Yod, .MemFinal],
    [.Bet, .Tet, .Nun, .Vav]
  ]
theorem v0_335_pair : verseCount .Hebrew v0_335 = 27 ∧ verseTotal .Hebrew v0_335 = 1204 := ⟨rfl, rfl⟩

/-- Job 15:3 (Pym 29, 749). -/
def v0_336 : VerseOf .Hebrew := [
    [.He, .Vav, .Kaf, .Het],
    [.Bet, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Kaf, .Vav, .NunFinal],
    [.Vav, .Mem, .Lamed, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Vav, .Ayin, .Yod, .Lamed],
    [.Bet, .MemFinal]
  ]
theorem v0_336_pair : verseCount .Hebrew v0_336 = 29 ∧ verseTotal .Hebrew v0_336 = 749 := ⟨rfl, rfl⟩

/-- Job 15:4 (Pym 27, 2586). -/
def v0_337 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Alef, .Tav, .He],
    [.Tav, .Pe, .Resh],
    [.Yod, .Resh, .Alef, .He],
    [.Vav, .Tav, .Gimel, .Resh, .Ayin],
    [.Shin, .Yod, .Het, .He],
    [.Lamed, .Pe, .Nun, .Yod],
    [.Alef, .Lamed]
  ]
theorem v0_337_pair : verseCount .Hebrew v0_337 = 27 ∧ verseTotal .Hebrew v0_337 = 2586 := ⟨rfl, rfl⟩

/-- Job 15:5 (Pym 28, 1775). -/
def v0_338 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Yod, .Alef, .Lamed, .PeFinal],
    [.Ayin, .Vav, .Nun, .KafFinal],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Tav, .Bet, .Het, .Resh],
    [.Lamed, .Shin, .Vav, .NunFinal],
    [.Ayin, .Resh, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_338_pair : verseCount .Hebrew v0_338 = 28 ∧ verseTotal .Hebrew v0_338 = 1775 := ⟨rfl, rfl⟩

/-- Job 15:6 (Pym 27, 1792). -/
def v0_339 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Shin, .Yod, .Ayin, .KafFinal],
    [.Pe, .Yod, .KafFinal],
    [.Vav, .Lamed, .Alef],
    [.Alef, .Nun, .Yod],
    [.Vav, .Shin, .Pe, .Tav, .Yod, .KafFinal],
    [.Yod, .Ayin, .Nun, .Vav],
    [.Bet, .KafFinal]
  ]
theorem v0_339_pair : verseCount .Hebrew v0_339 = 27 ∧ verseTotal .Hebrew v0_339 = 1792 := ⟨rfl, rfl⟩

/-- Job 15:7 (Pym 29, 2188). -/
def v0_340 : VerseOf .Hebrew := [
    [.He, .Resh, .Alef, .Yod, .Shin, .Vav, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Tav, .Vav, .Lamed, .Dalet],
    [.Vav, .Lamed, .Pe, .Nun, .Yod],
    [.Gimel, .Bet, .Ayin, .Vav, .Tav],
    [.Het, .Vav, .Lamed, .Lamed, .Tav]
  ]
theorem v0_340_pair : verseCount .Hebrew v0_340 = 29 ∧ verseTotal .Hebrew v0_340 = 2188 := ⟨rfl, rfl⟩

/-- Job 15:8 (Pym 26, 1742). -/
def v0_341 : VerseOf .Hebrew := [
    [.He, .Bet, .Samekh, .Vav, .Dalet],
    [.Alef, .Lamed, .Vav, .He],
    [.Tav, .Shin, .Mem, .Ayin],
    [.Vav, .Tav, .Gimel, .Resh, .Ayin],
    [.Alef, .Lamed, .Yod, .KafFinal],
    [.Het, .Kaf, .Mem, .He]
  ]
theorem v0_341_pair : verseCount .Hebrew v0_341 = 26 ∧ verseTotal .Hebrew v0_341 = 1742 := ⟨rfl, rfl⟩

/-- Job 15:9 (Pym 26, 1367). -/
def v0_342 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Dalet, .Ayin, .Tav],
    [.Vav, .Lamed, .Alef],
    [.Nun, .Dalet, .Ayin],
    [.Tav, .Bet, .Yod, .NunFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Mem, .Nun, .Vav],
    [.He, .Vav, .Alef]
  ]
theorem v0_342_pair : verseCount .Hebrew v0_342 = 26 ∧ verseTotal .Hebrew v0_342 = 1367 := ⟨rfl, rfl⟩

/-- Job 15:10 (Pym 26, 1471). -/
def v0_343 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Shin, .Bet],
    [.Gimel, .MemFinal],
    [.Yod, .Shin, .Yod, .Shin],
    [.Bet, .Nun, .Vav],
    [.Kaf, .Bet, .Yod, .Resh],
    [.Mem, .Alef, .Bet, .Yod, .KafFinal],
    [.Yod, .Mem, .Yod, .MemFinal]
  ]
theorem v0_343_pair : verseCount .Hebrew v0_343 = 26 ∧ verseTotal .Hebrew v0_343 = 1471 := ⟨rfl, rfl⟩

/-- Job 15:11 (Pym 25, 1541). -/
def v0_344 : VerseOf .Hebrew := [
    [.He, .Mem, .Ayin, .Tet],
    [.Mem, .Mem, .KafFinal],
    [.Tav, .Nun, .Het, .Mem, .Vav, .Tav],
    [.Alef, .Lamed],
    [.Vav, .Dalet, .Bet, .Resh],
    [.Lamed, .Alef, .Tet],
    [.Ayin, .Mem, .KafFinal]
  ]
theorem v0_344_pair : verseCount .Hebrew v0_344 = 25 ∧ verseTotal .Hebrew v0_344 = 1541 := ⟨rfl, rfl⟩

/-- Job 15:12 (Pym 23, 759). -/
def v0_345 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Yod, .Qof, .Het, .KafFinal],
    [.Lamed, .Bet, .KafFinal],
    [.Vav, .Mem, .He],
    [.Yod, .Resh, .Zayin, .Mem, .Vav, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod, .KafFinal]
  ]
theorem v0_345_pair : verseCount .Hebrew v0_345 = 23 ∧ verseTotal .Hebrew v0_345 = 759 := ⟨rfl, rfl⟩

/-- Job 15:13 (Pym 27, 1820). -/
def v0_346 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Tav, .Shin, .Yod, .Bet],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Resh, .Vav, .Het, .KafFinal],
    [.Vav, .He, .Tsadi, .Alef, .Tav],
    [.Mem, .Pe, .Yod, .KafFinal],
    [.Mem, .Lamed, .Yod, .NunFinal]
  ]
theorem v0_346_pair : verseCount .Hebrew v0_346 = 27 ∧ verseTotal .Hebrew v0_346 = 1820 := ⟨rfl, rfl⟩

/-- Job 15:14 (Pym 26, 1070). -/
def v0_347 : VerseOf .Hebrew := [
    [.Mem, .He],
    [.Alef, .Nun, .Vav, .Shin],
    [.Kaf, .Yod],
    [.Yod, .Zayin, .Kaf, .He],
    [.Vav, .Kaf, .Yod],
    [.Yod, .Tsadi, .Dalet, .Qof],
    [.Yod, .Lamed, .Vav, .Dalet],
    [.Alef, .Shin, .He]
  ]
theorem v0_347_pair : verseCount .Hebrew v0_347 = 26 ∧ verseTotal .Hebrew v0_347 = 1070 := ⟨rfl, rfl⟩

/-- Job 15:15 (Pym 30, 1217). -/
def v0_348 : VerseOf .Hebrew := [
    [.He, .NunFinal],
    [.Bet, .Qof, .Dalet, .Shin, .Vav],
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Vav, .Shin, .Mem, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Zayin, .Kaf, .Vav],
    [.Bet, .Ayin, .Yod, .Nun, .Yod, .Vav]
  ]
theorem v0_348_pair : verseCount .Hebrew v0_348 = 30 ∧ verseTotal .Hebrew v0_348 = 1217 := ⟨rfl, rfl⟩

/-- Job 15:16 (Pym 27, 1965). -/
def v0_349 : VerseOf .Hebrew := [
    [.Alef, .PeFinal],
    [.Kaf, .Yod],
    [.Nun, .Tav, .Ayin, .Bet],
    [.Vav, .Nun, .Alef, .Lamed, .Het],
    [.Alef, .Yod, .Shin],
    [.Shin, .Tav, .He],
    [.Kaf, .Mem, .Yod, .MemFinal],
    [.Ayin, .Vav, .Lamed, .He]
  ]
theorem v0_349_pair : verseCount .Hebrew v0_349 = 27 ∧ verseTotal .Hebrew v0_349 = 1965 := ⟨rfl, rfl⟩

/-- Job 15:17 (Pym 23, 1290). -/
def v0_350 : VerseOf .Hebrew := [
    [.Alef, .Het, .Vav, .KafFinal],
    [.Shin, .Mem, .Ayin],
    [.Lamed, .Yod],
    [.Vav, .Zayin, .He],
    [.Het, .Zayin, .Yod, .Tav, .Yod],
    [.Vav, .Alef, .Samekh, .Pe, .Resh, .He]
  ]
theorem v0_350_pair : verseCount .Hebrew v0_350 = 23 ∧ verseTotal .Hebrew v0_350 = 1290 := ⟨rfl, rfl⟩

/-- Job 15:18 (Pym 26, 1216). -/
def v0_351 : VerseOf .Hebrew := [
    [.Alef, .Shin, .Resh],
    [.Het, .Kaf, .Mem, .Yod, .MemFinal],
    [.Yod, .Gimel, .Yod, .Dalet, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Kaf, .Het, .Dalet, .Vav],
    [.Mem, .Alef, .Bet, .Vav, .Tav, .MemFinal]
  ]
theorem v0_351_pair : verseCount .Hebrew v0_351 = 26 ∧ verseTotal .Hebrew v0_351 = 1216 := ⟨rfl, rfl⟩

/-- Job 15:19 (Pym 28, 1936). -/
def v0_352 : VerseOf .Hebrew := [
    [.Lamed, .He, .MemFinal],
    [.Lamed, .Bet, .Dalet, .MemFinal],
    [.Nun, .Tav, .Nun, .He],
    [.He, .Alef, .Resh, .TsadiFinal],
    [.Vav, .Lamed, .Alef],
    [.Ayin, .Bet, .Resh],
    [.Zayin, .Resh],
    [.Bet, .Tav, .Vav, .Kaf, .MemFinal]
  ]
theorem v0_352_pair : verseCount .Hebrew v0_352 = 28 ∧ verseTotal .Hebrew v0_352 = 1936 := ⟨rfl, rfl⟩

/-- Job 15:20 (Pym 36, 2668). -/
def v0_353 : VerseOf .Hebrew := [
    [.Kaf, .Lamed],
    [.Yod, .Mem, .Yod],
    [.Resh, .Shin, .Ayin],
    [.He, .Vav, .Alef],
    [.Mem, .Tav, .Het, .Vav, .Lamed, .Lamed],
    [.Vav, .Mem, .Samekh, .Pe, .Resh],
    [.Shin, .Nun, .Yod, .MemFinal],
    [.Nun, .Tsadi, .Pe, .Nun, .Vav],
    [.Lamed, .Ayin, .Resh, .Yod, .TsadiFinal]
  ]
theorem v0_353_pair : verseCount .Hebrew v0_353 = 36 ∧ verseTotal .Hebrew v0_353 = 2668 := ⟨rfl, rfl⟩

/-- Job 15:21 (Pym 29, 1121). -/
def v0_354 : VerseOf .Hebrew := [
    [.Qof, .Vav, .Lamed],
    [.Pe, .Het, .Dalet, .Yod, .MemFinal],
    [.Bet, .Alef, .Zayin, .Nun, .Yod, .Vav],
    [.Bet, .Shin, .Lamed, .Vav, .MemFinal],
    [.Shin, .Vav, .Dalet, .Dalet],
    [.Yod, .Bet, .Vav, .Alef, .Nun, .Vav]
  ]
theorem v0_354_pair : verseCount .Hebrew v0_354 = 29 ∧ verseTotal .Hebrew v0_354 = 1121 := ⟨rfl, rfl⟩

/-- Job 15:22 (Pym 29, 1323). -/
def v0_355 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Alef, .Mem, .Yod, .NunFinal],
    [.Shin, .Vav, .Bet],
    [.Mem, .Nun, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Vav, .Tsadi, .Pe, .Vav],
    [.He, .Vav, .Alef],
    [.Alef, .Lamed, .Yod],
    [.Het, .Resh, .Bet]
  ]
theorem v0_355_pair : verseCount .Hebrew v0_355 = 29 ∧ verseTotal .Hebrew v0_355 = 1323 := ⟨rfl, rfl⟩

/-- Job 15:23 (Pym 32, 840). -/
def v0_356 : VerseOf .Hebrew := [
    [.Nun, .Dalet, .Dalet],
    [.He, .Vav, .Alef],
    [.Lamed, .Lamed, .Het, .MemFinal],
    [.Alef, .Yod, .He],
    [.Yod, .Dalet, .Ayin],
    [.Kaf, .Yod],
    [.Nun, .Kaf, .Vav, .NunFinal],
    [.Bet, .Yod, .Dalet, .Vav],
    [.Yod, .Vav, .MemFinal],
    [.Het, .Shin, .KafFinal]
  ]
theorem v0_356_pair : verseCount .Hebrew v0_356 = 32 ∧ verseTotal .Hebrew v0_356 = 840 := ⟨rfl, rfl⟩

/-- Job 15:24 (Pym 34, 2885). -/
def v0_357 : VerseOf .Hebrew := [
    [.Yod, .Bet, .Ayin, .Tav, .He, .Vav],
    [.Tsadi, .Resh],
    [.Vav, .Mem, .Tsadi, .Vav, .Qof, .He],
    [.Tav, .Tav, .Qof, .Pe, .He, .Vav],
    [.Kaf, .Mem, .Lamed, .KafFinal],
    [.Ayin, .Tav, .Yod, .Dalet],
    [.Lamed, .Kaf, .Yod, .Dalet, .Vav, .Resh]
  ]
theorem v0_357_pair : verseCount .Hebrew v0_357 = 34 ∧ verseTotal .Hebrew v0_357 = 2885 := ⟨rfl, rfl⟩

/-- Job 15:25 (Pym 23, 1142). -/
def v0_358 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Nun, .Tet, .He],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Yod, .Dalet, .Vav],
    [.Vav, .Alef, .Lamed],
    [.Shin, .Dalet, .Yod],
    [.Yod, .Tav, .Gimel, .Bet, .Resh]
  ]
theorem v0_358_pair : verseCount .Hebrew v0_358 = 23 ∧ verseTotal .Hebrew v0_358 = 1142 := ⟨rfl, rfl⟩

/-- Job 15:26 (Pym 25, 860). -/
def v0_359 : VerseOf .Hebrew := [
    [.Yod, .Resh, .Vav, .TsadiFinal],
    [.Alef, .Lamed, .Yod, .Vav],
    [.Bet, .Tsadi, .Vav, .Alef, .Resh],
    [.Bet, .Ayin, .Bet, .Yod],
    [.Gimel, .Bet, .Yod],
    [.Mem, .Gimel, .Nun, .Yod, .Vav]
  ]
theorem v0_359_pair : verseCount .Hebrew v0_359 = 25 ∧ verseTotal .Hebrew v0_359 = 860 := ⟨rfl, rfl⟩

/-- Job 15:27 (Pym 28, 1050). -/
def v0_360 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Kaf, .Samekh, .He],
    [.Pe, .Nun, .Yod, .Vav],
    [.Bet, .Het, .Lamed, .Bet, .Vav],
    [.Vav, .Yod, .Ayin, .Shin],
    [.Pe, .Yod, .Mem, .He],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Samekh, .Lamed]
  ]
theorem v0_360_pair : verseCount .Hebrew v0_360 = 28 ∧ verseTotal .Hebrew v0_360 = 1050 := ⟨rfl, rfl⟩

/-- Job 15:28 (Pym 43, 3576). -/
def v0_361 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Shin, .Kaf, .Vav, .NunFinal],
    [.Ayin, .Resh, .Yod, .MemFinal],
    [.Nun, .Kaf, .Het, .Dalet, .Vav, .Tav],
    [.Bet, .Tav, .Yod, .MemFinal],
    [.Lamed, .Alef],
    [.Yod, .Shin, .Bet, .Vav],
    [.Lamed, .Mem, .Vav],
    [.Alef, .Shin, .Resh],
    [.He, .Tav, .Ayin, .Tav, .Dalet, .Vav],
    [.Lamed, .Gimel, .Lamed, .Yod, .MemFinal]
  ]
theorem v0_361_pair : verseCount .Hebrew v0_361 = 43 ∧ verseTotal .Hebrew v0_361 = 3576 := ⟨rfl, rfl⟩

/-- Job 15:29 (Pym 31, 1400). -/
def v0_362 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Ayin, .Shin, .Resh],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Qof, .Vav, .MemFinal],
    [.Het, .Yod, .Lamed, .Vav],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Tet, .He],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Nun, .Lamed, .MemFinal]
  ]
theorem v0_362_pair : verseCount .Hebrew v0_362 = 31 ∧ verseTotal .Hebrew v0_362 = 1400 := ⟨rfl, rfl⟩

/-- Job 15:30 (Pym 38, 3344). -/
def v0_363 : VerseOf .Hebrew := [
    [.Lamed, .Alef],
    [.Yod, .Samekh, .Vav, .Resh],
    [.Mem, .Nun, .Yod],
    [.Het, .Shin, .KafFinal],
    [.Yod, .Nun, .Qof, .Tav, .Vav],
    [.Tav, .Yod, .Bet, .Shin],
    [.Shin, .Lamed, .He, .Bet, .Tav],
    [.Vav, .Yod, .Samekh, .Vav, .Resh],
    [.Bet, .Resh, .Vav, .Het],
    [.Pe, .Yod, .Vav]
  ]
theorem v0_363_pair : verseCount .Hebrew v0_363 = 38 ∧ verseTotal .Hebrew v0_363 = 3344 := ⟨rfl, rfl⟩

/-- Job 15:31 (Pym 28, 2774). -/
def v0_364 : VerseOf .Hebrew := [
    [.Alef, .Lamed],
    [.Yod, .Alef, .Mem, .NunFinal],
    [.Bet, .Shin, .Vav],
    [.Nun, .Tav, .Ayin, .He],
    [.Kaf, .Yod],
    [.Shin, .Vav, .Alef],
    [.Tav, .He, .Yod, .He],
    [.Tav, .Mem, .Vav, .Resh, .Tav, .Vav]
  ]
theorem v0_364_pair : verseCount .Hebrew v0_364 = 28 ∧ verseTotal .Hebrew v0_364 = 2774 := ⟨rfl, rfl⟩

/-- Job 15:32 (Pym 23, 1484). -/
def v0_365 : VerseOf .Hebrew := [
    [.Bet, .Lamed, .Alef],
    [.Yod, .Vav, .Mem, .Vav],
    [.Tav, .Mem, .Lamed, .Alef],
    [.Vav, .Kaf, .Pe, .Tav, .Vav],
    [.Lamed, .Alef],
    [.Resh, .Ayin, .Nun, .Nun, .He]
  ]
theorem v0_365_pair : verseCount .Hebrew v0_365 = 23 ∧ verseTotal .Hebrew v0_365 = 1484 := ⟨rfl, rfl⟩

/-- Job 15:33 (Pym 25, 1888). -/
def v0_366 : VerseOf .Hebrew := [
    [.Yod, .Het, .Mem, .Samekh],
    [.Kaf, .Gimel, .Pe, .NunFinal],
    [.Bet, .Samekh, .Resh, .Vav],
    [.Vav, .Yod, .Shin, .Lamed, .KafFinal],
    [.Kaf, .Zayin, .Yod, .Tav],
    [.Nun, .Tsadi, .Tav, .Vav]
  ]
theorem v0_366_pair : verseCount .Hebrew v0_366 = 25 ∧ verseTotal .Hebrew v0_366 = 1888 := ⟨rfl, rfl⟩

/-- Job 15:34 (Pym 27, 1446). -/
def v0_367 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Ayin, .Dalet, .Tav],
    [.Het, .Nun, .PeFinal],
    [.Gimel, .Lamed, .Mem, .Vav, .Dalet],
    [.Vav, .Alef, .Shin],
    [.Alef, .Kaf, .Lamed, .He],
    [.Alef, .He, .Lamed, .Yod],
    [.Shin, .Het, .Dalet]
  ]
theorem v0_367_pair : verseCount .Hebrew v0_367 = 27 ∧ verseTotal .Hebrew v0_367 = 1446 := ⟨rfl, rfl⟩

/-- Job 15:35 (Pym 26, 1329). -/
def v0_368 : VerseOf .Hebrew := [
    [.He, .Resh, .He],
    [.Ayin, .Mem, .Lamed],
    [.Vav, .Yod, .Lamed, .Dalet],
    [.Alef, .Vav, .NunFinal],
    [.Vav, .Bet, .Tet, .Nun, .MemFinal],
    [.Tav, .Kaf, .Yod, .NunFinal],
    [.Mem, .Resh, .Mem, .He]
  ]
theorem v0_368_pair : verseCount .Hebrew v0_368 = 26 ∧ verseTotal .Hebrew v0_368 = 1329 := ⟨rfl, rfl⟩

/-- Job 16:1 (Pym 13, 412). -/
def v0_369 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Ayin, .NunFinal],
    [.Alef, .Yod, .Vav, .Bet],
    [.Vav, .Yod, .Alef, .Mem, .Resh]
  ]
theorem v0_369_pair : verseCount .Hebrew v0_369 = 13 ∧ verseTotal .Hebrew v0_369 = 412 := ⟨rfl, rfl⟩

/-- Job 16:2 (Pym 25, 1882). -/
def v0_370 : VerseOf .Hebrew := [
    [.Shin, .Mem, .Ayin, .Tav, .Yod],
    [.Kaf, .Alef, .Lamed, .He],
    [.Resh, .Bet, .Vav, .Tav],
    [.Mem, .Nun, .Het, .Mem, .Yod],
    [.Ayin, .Mem, .Lamed],
    [.Kaf, .Lamed, .Kaf, .MemFinal]
  ]
theorem v0_370_pair : verseCount .Hebrew v0_370 = 25 ∧ verseTotal .Hebrew v0_370 = 1882 := ⟨rfl, rfl⟩

/-- Job 16:3 (Pym 27, 1632). -/
def v0_371 : VerseOf .Hebrew := [
    [.He, .Qof, .TsadiFinal],
    [.Lamed, .Dalet, .Bet, .Resh, .Yod],
    [.Resh, .Vav, .Het],
    [.Alef, .Vav],
    [.Mem, .He],
    [.Yod, .Mem, .Resh, .Yod, .Tsadi, .KafFinal],
    [.Kaf, .Yod],
    [.Tav, .Ayin, .Nun, .He]
  ]
theorem v0_371_pair : verseCount .Hebrew v0_371 = 27 ∧ verseTotal .Hebrew v0_371 = 1632 := ⟨rfl, rfl⟩

/-- Job 16:4 (Pym 64, 3889). -/
def v0_372 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Alef, .Nun, .Kaf, .Yod],
    [.Kaf, .Kaf, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Lamed, .Vav],
    [.Yod, .Shin],
    [.Nun, .Pe, .Shin, .Kaf, .MemFinal],
    [.Tav, .Het, .Tav],
    [.Nun, .Pe, .Shin, .Yod],
    [.Alef, .Het, .Bet, .Yod, .Resh, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Lamed, .Yod, .MemFinal],
    [.Vav, .Alef, .Nun, .Yod, .Ayin, .He],
    [.Ayin, .Lamed, .Yod, .Kaf, .MemFinal],
    [.Bet, .Mem, .Vav],
    [.Resh, .Alef, .Shin, .Yod]
  ]
theorem v0_372_pair : verseCount .Hebrew v0_372 = 64 ∧ verseTotal .Hebrew v0_372 = 3889 := ⟨rfl, rfl⟩

/-- Job 16:5 (Pym 23, 1528). -/
def v0_373 : VerseOf .Hebrew := [
    [.Alef, .Alef, .Mem, .Tsadi, .Kaf, .MemFinal],
    [.Bet, .Mem, .Vav],
    [.Pe, .Yod],
    [.Vav, .Nun, .Yod, .Dalet],
    [.Shin, .Pe, .Tav, .Yod],
    [.Yod, .Het, .Shin, .KafFinal]
  ]
theorem v0_373_pair : verseCount .Hebrew v0_373 = 23 ∧ verseTotal .Hebrew v0_373 = 1528 := ⟨rfl, rfl⟩

/-- Job 16:6 (Pym 32, 919). -/
def v0_374 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Alef, .Dalet, .Bet, .Resh, .He],
    [.Lamed, .Alef],
    [.Yod, .Het, .Shin, .KafFinal],
    [.Kaf, .Alef, .Bet, .Yod],
    [.Vav, .Alef, .Het, .Dalet, .Lamed, .He],
    [.Mem, .He],
    [.Mem, .Nun, .Yod],
    [.Yod, .He, .Lamed, .KafFinal]
  ]
theorem v0_374_pair : verseCount .Hebrew v0_374 = 32 ∧ verseTotal .Hebrew v0_374 = 919 := ⟨rfl, rfl⟩

/-- Job 16:7 (Pym 21, 1877). -/
def v0_375 : VerseOf .Hebrew := [
    [.Alef, .KafFinal],
    [.Ayin, .Tav, .He],
    [.He, .Lamed, .Alef, .Nun, .Yod],
    [.He, .Shin, .Mem, .Vav, .Tav],
    [.Kaf, .Lamed],
    [.Ayin, .Dalet, .Tav, .Yod]
  ]
theorem v0_375_pair : verseCount .Hebrew v0_375 = 21 ∧ verseTotal .Hebrew v0_375 = 1877 := ⟨rfl, rfl⟩

/-- Job 16:8 (Pym 31, 1522). -/
def v0_376 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Qof, .Mem, .Tet, .Nun, .Yod],
    [.Lamed, .Ayin, .Dalet],
    [.He, .Yod, .He],
    [.Vav, .Yod, .Qof, .MemFinal],
    [.Bet, .Yod],
    [.Kaf, .Het, .Shin, .Yod],
    [.Bet, .Pe, .Nun, .Yod],
    [.Yod, .Ayin, .Nun, .He]
  ]
theorem v0_376_pair : verseCount .Hebrew v0_376 = 31 ∧ verseTotal .Hebrew v0_376 = 1522 := ⟨rfl, rfl⟩

/-- Job 16:9 (Pym 39, 2428). -/
def v0_377 : VerseOf .Hebrew := [
    [.Alef, .Pe, .Vav],
    [.Tet, .Resh, .PeFinal],
    [.Vav, .Yod, .Shin, .Tet, .Mem, .Nun, .Yod],
    [.Het, .Resh, .Qof],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Shin, .Nun, .Yod, .Vav],
    [.Tsadi, .Resh, .Yod],
    [.Yod, .Lamed, .Tet, .Vav, .Shin],
    [.Ayin, .Yod, .Nun, .Yod, .Vav],
    [.Lamed, .Yod]
  ]
theorem v0_377_pair : verseCount .Hebrew v0_377 = 39 ∧ verseTotal .Hebrew v0_377 = 2428 := ⟨rfl, rfl⟩

/-- Job 16:10 (Pym 37, 1656). -/
def v0_378 : VerseOf .Hebrew := [
    [.Pe, .Ayin, .Resh, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Bet, .Pe, .Yod, .He, .MemFinal],
    [.Bet, .Het, .Resh, .Pe, .He],
    [.He, .Kaf, .Vav],
    [.Lamed, .Het, .Yod, .Yod],
    [.Yod, .Het, .Dalet],
    [.Ayin, .Lamed, .Yod],
    [.Yod, .Tav, .Mem, .Lamed, .Alef, .Vav, .NunFinal]
  ]
theorem v0_378_pair : verseCount .Hebrew v0_378 = 37 ∧ verseTotal .Hebrew v0_378 = 1656 := ⟨rfl, rfl⟩

/-- Job 16:11 (Pym 31, 1550). -/
def v0_379 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Gimel, .Yod, .Resh, .Nun, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed],
    [.Ayin, .Vav, .Yod, .Lamed],
    [.Vav, .Ayin, .Lamed],
    [.Yod, .Dalet, .Yod],
    [.Resh, .Shin, .Ayin, .Yod, .MemFinal],
    [.Yod, .Resh, .Tet, .Nun, .Yod]
  ]
theorem v0_379_pair : verseCount .Hebrew v0_379 = 31 ∧ verseTotal .Hebrew v0_379 = 1550 := ⟨rfl, rfl⟩

/-- Job 16:12 (Pym 47, 2753). -/
def v0_380 : VerseOf .Hebrew := [
    [.Shin, .Lamed, .Vav],
    [.He, .Yod, .Yod, .Tav, .Yod],
    [.Vav, .Yod, .Pe, .Resh, .Pe, .Resh, .Nun, .Yod],
    [.Vav, .Alef, .Het, .Zayin],
    [.Bet, .Ayin, .Resh, .Pe, .Yod],
    [.Vav, .Yod, .Pe, .Tsadi, .Pe, .Tsadi, .Nun, .Yod],
    [.Vav, .Yod, .Qof, .Yod, .Mem, .Nun, .Yod],
    [.Lamed, .Vav],
    [.Lamed, .Mem, .Tet, .Resh, .He]
  ]
theorem v0_380_pair : verseCount .Hebrew v0_380 = 47 ∧ verseTotal .Hebrew v0_380 = 2753 := ⟨rfl, rfl⟩

/-- Job 16:13 (Pym 42, 2722). -/
def v0_381 : VerseOf .Hebrew := [
    [.Yod, .Samekh, .Bet, .Vav],
    [.Ayin, .Lamed, .Yod],
    [.Resh, .Bet, .Yod, .Vav],
    [.Yod, .Pe, .Lamed, .Het],
    [.Kaf, .Lamed, .Yod, .Vav, .Tav, .Yod],
    [.Vav, .Lamed, .Alef],
    [.Yod, .Het, .Mem, .Vav, .Lamed],
    [.Yod, .Shin, .Pe, .KafFinal],
    [.Lamed, .Alef, .Resh, .TsadiFinal],
    [.Mem, .Resh, .Resh, .Tav, .Yod]
  ]
theorem v0_381_pair : verseCount .Hebrew v0_381 = 42 ∧ verseTotal .Hebrew v0_381 = 2722 := ⟨rfl, rfl⟩

/-- Job 16:14 (Pym 28, 2061). -/
def v0_382 : VerseOf .Hebrew := [
    [.Yod, .Pe, .Resh, .Tsadi, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Ayin, .Lamed],
    [.Pe, .Nun, .Yod],
    [.Pe, .Resh, .TsadiFinal],
    [.Yod, .Resh, .TsadiFinal],
    [.Ayin, .Lamed, .Yod],
    [.Kaf, .Gimel, .Bet, .Vav, .Resh]
  ]
theorem v0_382_pair : verseCount .Hebrew v0_382 = 28 ∧ verseTotal .Hebrew v0_382 = 2061 := ⟨rfl, rfl⟩

/-- Job 16:15 (Pym 28, 2905). -/
def v0_383 : VerseOf .Hebrew := [
    [.Shin, .Qof],
    [.Tav, .Pe, .Resh, .Tav, .Yod],
    [.Ayin, .Lamed, .Yod],
    [.Gimel, .Lamed, .Dalet, .Yod],
    [.Vav, .Ayin, .Lamed, .Lamed, .Tav, .Yod],
    [.Bet, .Ayin, .Pe, .Resh],
    [.Qof, .Resh, .Nun, .Yod]
  ]
theorem v0_383_pair : verseCount .Hebrew v0_383 = 28 ∧ verseTotal .Hebrew v0_383 = 2905 := ⟨rfl, rfl⟩

/-- Job 16:16 (Pym 28, 1747). -/
def v0_384 : VerseOf .Hebrew := [
    [.Pe, .Nun, .Yod],
    [.Het, .Mem, .Resh, .Mem, .Resh, .He],
    [.Mem, .Nun, .Yod],
    [.Bet, .Kaf, .Yod],
    [.Vav, .Ayin, .Lamed],
    [.Ayin, .Pe, .Ayin, .Pe, .Yod],
    [.Tsadi, .Lamed, .Mem, .Vav, .Tav]
  ]
theorem v0_384_pair : verseCount .Hebrew v0_384 = 28 ∧ verseTotal .Hebrew v0_384 = 1747 := ⟨rfl, rfl⟩

/-- Job 16:17 (Pym 20, 1309). -/
def v0_385 : VerseOf .Hebrew := [
    [.Ayin, .Lamed],
    [.Lamed, .Alef],
    [.Het, .Mem, .Samekh],
    [.Bet, .Kaf, .Pe, .Yod],
    [.Vav, .Tav, .Pe, .Lamed, .Tav, .Yod],
    [.Zayin, .Kaf, .He]
  ]
theorem v0_385_pair : verseCount .Hebrew v0_385 = 20 ∧ verseTotal .Hebrew v0_385 = 1309 := ⟨rfl, rfl⟩

/-- Job 16:18 (Pym 28, 1731). -/
def v0_386 : VerseOf .Hebrew := [
    [.Alef, .Resh, .TsadiFinal],
    [.Alef, .Lamed],
    [.Tav, .Kaf, .Samekh, .Yod],
    [.Dalet, .Mem, .Yod],
    [.Vav, .Alef, .Lamed],
    [.Yod, .He, .Yod],
    [.Mem, .Qof, .Vav, .MemFinal],
    [.Lamed, .Zayin, .Ayin, .Qof, .Tav, .Yod]
  ]
theorem v0_386_pair : verseCount .Hebrew v0_386 = 28 ∧ verseTotal .Hebrew v0_386 = 1731 := ⟨rfl, rfl⟩

/-- Job 16:19 (Pym 28, 1717). -/
def v0_387 : VerseOf .Hebrew := [
    [.Gimel, .MemFinal],
    [.Ayin, .Tav, .He],
    [.He, .Nun, .He],
    [.Bet, .Shin, .Mem, .Yod, .MemFinal],
    [.Ayin, .Dalet, .Yod],
    [.Vav, .Shin, .He, .Dalet, .Yod],
    [.Bet, .Mem, .Resh, .Vav, .Mem, .Yod, .MemFinal]
  ]
theorem v0_387_pair : verseCount .Hebrew v0_387 = 28 ∧ verseTotal .Hebrew v0_387 = 1717 := ⟨rfl, rfl⟩

/-- Job 16:20 (Pym 22, 792). -/
def v0_388 : VerseOf .Hebrew := [
    [.Mem, .Lamed, .Yod, .Tsadi, .Yod],
    [.Resh, .Ayin, .Yod],
    [.Alef, .Lamed],
    [.Alef, .Lamed, .Vav, .He],
    [.Dalet, .Lamed, .Pe, .He],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_388_pair : verseCount .Hebrew v0_388 = 22 ∧ verseTotal .Hebrew v0_388 = 792 := ⟨rfl, rfl⟩

/-- Job 16:21 (Pym 26, 851). -/
def v0_389 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Vav, .Kaf, .Het],
    [.Lamed, .Gimel, .Bet, .Resh],
    [.Ayin, .MemFinal],
    [.Alef, .Lamed, .Vav, .He],
    [.Vav, .Bet, .NunFinal],
    [.Alef, .Dalet, .MemFinal],
    [.Lamed, .Resh, .Ayin, .He, .Vav]
  ]
theorem v0_389_pair : verseCount .Hebrew v0_389 = 26 ∧ verseTotal .Hebrew v0_389 = 851 := ⟨rfl, rfl⟩

/-- Job 16:22 (Pym 29, 2204). -/
def v0_390 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Shin, .Nun, .Vav, .Tav],
    [.Mem, .Samekh, .Pe, .Resh],
    [.Yod, .Alef, .Tav, .Yod, .Vav],
    [.Vav, .Alef, .Resh, .Het],
    [.Lamed, .Alef],
    [.Alef, .Shin, .Vav, .Bet],
    [.Alef, .He, .Lamed, .KafFinal]
  ]
theorem v0_390_pair : verseCount .Hebrew v0_390 = 29 ∧ verseTotal .Hebrew v0_390 = 2204 := ⟨rfl, rfl⟩

/-- Job 17:1 (Pym 23, 874). -/
def v0_391 : VerseOf .Hebrew := [
    [.Resh, .Vav, .Het, .Yod],
    [.Het, .Bet, .Lamed, .He],
    [.Yod, .Mem, .Yod],
    [.Nun, .Zayin, .Ayin, .Kaf, .Vav],
    [.Qof, .Bet, .Resh, .Yod, .MemFinal],
    [.Lamed, .Yod]
  ]
theorem v0_391_pair : verseCount .Hebrew v0_391 = 23 ∧ verseTotal .Hebrew v0_391 = 874 := ⟨rfl, rfl⟩

/-- Job 17:2 (Pym 28, 2000). -/
def v0_392 : VerseOf .Hebrew := [
    [.Alef, .MemFinal],
    [.Lamed, .Alef],
    [.He, .Tav, .Lamed, .Yod, .MemFinal],
    [.Ayin, .Mem, .Dalet, .Yod],
    [.Vav, .Bet, .He, .Mem, .Resh, .Vav, .Tav, .MemFinal],
    [.Tav, .Lamed, .NunFinal],
    [.Ayin, .Yod, .Nun, .Yod]
  ]
theorem v0_392_pair : verseCount .Hebrew v0_392 = 28 ∧ verseTotal .Hebrew v0_392 = 2000 := ⟨rfl, rfl⟩

/-- Job 17:3 (Pym 27, 1564). -/
def v0_393 : VerseOf .Hebrew := [
    [.Shin, .Yod, .Mem, .He],
    [.Nun, .Alef],
    [.Ayin, .Resh, .Bet, .Nun, .Yod],
    [.Ayin, .Mem, .KafFinal],
    [.Mem, .Yod],
    [.He, .Vav, .Alef],
    [.Lamed, .Yod, .Dalet, .Yod],
    [.Yod, .Tav, .Qof, .Ayin]
  ]
theorem v0_393_pair : verseCount .Hebrew v0_393 = 27 ∧ verseTotal .Hebrew v0_393 = 1564 := ⟨rfl, rfl⟩

/-- Job 17:4 (Pym 23, 1993). -/
def v0_394 : VerseOf .Hebrew := [
    [.Kaf, .Yod],
    [.Lamed, .Bet, .MemFinal],
    [.Tsadi, .Pe, .Nun, .Tav],
    [.Mem, .Shin, .Kaf, .Lamed],
    [.Ayin, .Lamed],
    [.Kaf, .NunFinal],
    [.Lamed, .Alef],
    [.Tav, .Resh, .Mem, .MemFinal]
  ]
theorem v0_394_pair : verseCount .Hebrew v0_394 = 23 ∧ verseTotal .Hebrew v0_394 = 1993 := ⟨rfl, rfl⟩

/-- Job 17:5 (Pym 26, 1234). -/
def v0_395 : VerseOf .Hebrew := [
    [.Lamed, .Het, .Lamed, .Qof],
    [.Yod, .Gimel, .Yod, .Dalet],
    [.Resh, .Ayin, .Yod, .MemFinal],
    [.Vav, .Ayin, .Yod, .Nun, .Yod],
    [.Bet, .Nun, .Yod, .Vav],
    [.Tav, .Kaf, .Lamed, .Nun, .He]
  ]
theorem v0_395_pair : verseCount .Hebrew v0_395 = 26 ∧ verseTotal .Hebrew v0_395 = 1234 := ⟨rfl, rfl⟩

/-- Job 17:6 (Pym 27, 1841). -/
def v0_396 : VerseOf .Hebrew := [
    [.Vav, .He, .Tsadi, .Gimel, .Nun, .Yod],
    [.Lamed, .Mem, .Shin, .Lamed],
    [.Ayin, .Mem, .Yod, .MemFinal],
    [.Vav, .Tav, .Pe, .Tav],
    [.Lamed, .Pe, .Nun, .Yod, .MemFinal],
    [.Alef, .He, .Yod, .He]
  ]
theorem v0_396_pair : verseCount .Hebrew v0_396 = 27 ∧ verseTotal .Hebrew v0_396 = 1841 := ⟨rfl, rfl⟩

/-- Job 17:7 (Pym 23, 1547). -/
def v0_397 : VerseOf .Hebrew := [
    [.Vav, .Tav, .Kaf, .He],
    [.Mem, .Kaf, .Ayin, .Shin],
    [.Ayin, .Yod, .Nun, .Yod],
    [.Vav, .Yod, .Tsadi, .Resh, .Yod],
    [.Kaf, .Tsadi, .Lamed],
    [.Kaf, .Lamed, .MemFinal]
  ]
theorem v0_397_pair : verseCount .Hebrew v0_397 = 23 ∧ verseTotal .Hebrew v0_397 = 1547 := ⟨rfl, rfl⟩

/-- Job 17:8 (Pym 28, 2708). -/
def v0_398 : VerseOf .Hebrew := [
    [.Yod, .Shin, .Mem, .Vav],
    [.Yod, .Shin, .Resh, .Yod, .MemFinal],
    [.Ayin, .Lamed],
    [.Zayin, .Alef, .Tav],
    [.Vav, .Nun, .Qof, .Yod],
    [.Ayin, .Lamed],
    [.Het, .Nun, .PeFinal],
    [.Yod, .Tav, .Ayin, .Resh, .Resh]
  ]
theorem v0_398_pair : verseCount .Hebrew v0_398 = 28 ∧ verseTotal .Hebrew v0_398 = 2708 := ⟨rfl, rfl⟩

/-- Job 17:9 (Pym 28, 1041). -/
def v0_399 : VerseOf .Hebrew := [
    [.Vav, .Yod, .Alef, .Het, .Zayin],
    [.Tsadi, .Dalet, .Yod, .Qof],
    [.Dalet, .Resh, .Kaf, .Vav],
    [.Vav, .Tet, .He, .Resh],
    [.Yod, .Dalet, .Yod, .MemFinal],
    [.Yod, .Samekh, .Yod, .PeFinal],
    [.Alef, .Mem, .TsadiFinal]
  ]
theorem v0_399_pair : verseCount .Hebrew v0_399 = 28 ∧ verseTotal .Hebrew v0_399 = 1041 := ⟨rfl, rfl⟩
