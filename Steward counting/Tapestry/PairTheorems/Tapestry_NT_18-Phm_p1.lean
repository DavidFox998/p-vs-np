/-!
# The Tapestry — NT 18-Phm, part 1 of 1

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


/-- Philemon 1:1 (Pym 75, 10791). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Omicron, .Nu, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omega],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 75 ∧ verseTotal .Greek v0_0 = 10791 := ⟨rfl, rfl⟩

/-- Philemon 1:2 (Pym 67, 9642). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Phi, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Pi, .Pi, .Omega],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 67 ∧ verseTotal .Greek v0_1 = 9642 := ⟨rfl, rfl⟩

/-- Philemon 1:3 (Pym 56, 7306). -/
def v0_2 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 56 ∧ verseTotal .Greek v0_2 = 7306 := ⟨rfl, rfl⟩

/-- Philemon 1:4 (Pym 61, 11527). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 61 ∧ verseTotal .Greek v0_3 = 11527 := ⟨rfl, rfl⟩

/-- Philemon 1:5 (Pym 78, 9219). -/
def v0_4 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 78 ∧ verseTotal .Greek v0_4 = 9219 := ⟨rfl, rfl⟩

/-- Philemon 1:6 (Pym 82, 10571). -/
def v0_5 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 82 ∧ verseTotal .Greek v0_5 = 10571 := ⟨rfl, rfl⟩

/-- Philemon 1:7 (Pym 89, 9565). -/
def v0_6 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Pi, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 89 ∧ verseTotal .Greek v0_6 = 9565 := ⟨rfl, rfl⟩

/-- Philemon 1:8 (Pym 51, 6132). -/
def v0_7 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Eta, .Kappa, .Omicron, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 51 ∧ verseTotal .Greek v0_7 = 6132 := ⟨rfl, rfl⟩

/-- Philemon 1:9 (Pym 81, 10563). -/
def v0_8 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 81 ∧ verseTotal .Greek v0_8 = 10563 := ⟨rfl, rfl⟩

/-- Philemon 1:10 (Pym 58, 5667). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Eta, .Sigma, .Iota, .Mu, .Omicron, .Nu]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 58 ∧ verseTotal .Greek v0_9 = 5667 := ⟨rfl, rfl⟩

/-- Philemon 1:11 (Pym 43, 5172). -/
def v0_10 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 43 ∧ verseTotal .Greek v0_10 = 5172 := ⟨rfl, rfl⟩

/-- Philemon 1:12 (Pym 40, 5050). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 40 ∧ verseTotal .Greek v0_11 = 5050 := ⟨rfl, rfl⟩

/-- Philemon 1:13 (Pym 79, 8370). -/
def v0_12 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 79 ∧ verseTotal .Greek v0_12 = 8370 := ⟨rfl, rfl⟩

/-- Philemon 1:14 (Pym 84, 8860). -/
def v0_13 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 84 ∧ verseTotal .Greek v0_13 = 8860 := ⟨rfl, rfl⟩

/-- Philemon 1:15 (Pym 52, 8061). -/
def v0_14 : VerseOf .Greek := [
    [.Tau, .Alpha, .Chi, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 52 ∧ verseTotal .Greek v0_14 = 8061 := ⟨rfl, rfl⟩

/-- Philemon 1:16 (Pym 89, 9073). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 89 ∧ verseTotal .Greek v0_15 = 9073 := ⟨rfl, rfl⟩

/-- Philemon 1:17 (Pym 39, 5344). -/
def v0_16 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Beta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 39 ∧ verseTotal .Greek v0_16 = 5344 := ⟨rfl, rfl⟩

/-- Philemon 1:18 (Pym 39, 2886). -/
def v0_17 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Eta, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Eta],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Omicron, .Gamma, .Alpha]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 39 ∧ verseTotal .Greek v0_17 = 2886 := ⟨rfl, rfl⟩

/-- Philemon 1:19 (Pym 75, 9818). -/
def v0_18 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 75 ∧ verseTotal .Greek v0_18 = 9818 := ⟨rfl, rfl⟩

/-- Philemon 1:20 (Pym 59, 8392). -/
def v0_19 : VerseOf .Greek := [
    [.Nu, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Alpha, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 59 ∧ verseTotal .Greek v0_19 = 8392 := ⟨rfl, rfl⟩

/-- Philemon 1:21 (Pym 56, 7338). -/
def v0_20 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 56 ∧ verseTotal .Greek v0_20 = 7338 := ⟨rfl, rfl⟩

/-- Philemon 1:22 (Pym 72, 8741). -/
def v0_21 : VerseOf .Greek := [
    [.Alpha, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Zeta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Xi, .Epsilon, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 72 ∧ verseTotal .Greek v0_21 = 8741 := ⟨rfl, rfl⟩

/-- Philemon 1:23 (Pym 48, 7732). -/
def v0_22 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 48 ∧ verseTotal .Greek v0_22 = 7732 := ⟨rfl, rfl⟩

/-- Philemon 1:24 (Pym 40, 4415). -/
def v0_23 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Delta, .Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 40 ∧ verseTotal .Greek v0_23 = 4415 := ⟨rfl, rfl⟩

/-- Philemon 1:25 (Pym 47, 8609). -/
def v0_24 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 47 ∧ verseTotal .Greek v0_24 = 8609 := ⟨rfl, rfl⟩
