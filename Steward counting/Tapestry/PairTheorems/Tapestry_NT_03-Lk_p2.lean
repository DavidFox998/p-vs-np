/-!
# The Tapestry — NT 03-Lk, part 2 of 3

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


/-- Luke 8:49 (Pym 99, 12850). -/
def v1_0 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Sigma, .Kappa, .Upsilon, .Lambda, .Lambda, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 99 ∧ verseTotal .Greek v1_0 = 12850 := ⟨rfl, rfl⟩

/-- Luke 8:50 (Pym 61, 7842). -/
def v1_1 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 61 ∧ verseTotal .Greek v1_1 = 7842 := ⟨rfl, rfl⟩

/-- Luke 8:51 (Pym 111, 10853). -/
def v1_2 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 111 ∧ verseTotal .Greek v1_2 = 10853 := ⟨rfl, rfl⟩

/-- Luke 8:52 (Pym 74, 4525). -/
def v1_3 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 74 ∧ verseTotal .Greek v1_3 = 4525 := ⟨rfl, rfl⟩

/-- Luke 8:53 (Pym 35, 3591). -/
def v1_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 35 ∧ verseTotal .Greek v1_4 = 3591 := ⟨rfl, rfl⟩

/-- Luke 8:54 (Pym 53, 7145). -/
def v1_5 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 53 ∧ verseTotal .Greek v1_5 = 7145 := ⟨rfl, rfl⟩

/-- Luke 8:55 (Pym 72, 6758). -/
def v1_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 72 ∧ verseTotal .Greek v1_6 = 6758 := ⟨rfl, rfl⟩

/-- Luke 8:56 (Pym 66, 4590). -/
def v1_7 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 66 ∧ verseTotal .Greek v1_7 = 4590 := ⟨rfl, rfl⟩

/-- Luke 9:1 (Pym 93, 8985). -/
def v1_8 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 93 ∧ verseTotal .Greek v1_8 = 8985 := ⟨rfl, rfl⟩

/-- Luke 9:2 (Pym 68, 6714). -/
def v1_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 68 ∧ verseTotal .Greek v1_9 = 6714 := ⟨rfl, rfl⟩

/-- Luke 9:3 (Pym 101, 9940). -/
def v1_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Nu, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 101 ∧ verseTotal .Greek v1_10 = 9940 := ⟨rfl, rfl⟩

/-- Luke 9:4 (Pym 54, 2657). -/
def v1_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 54 ∧ verseTotal .Greek v1_11 = 2657 := ⟨rfl, rfl⟩

/-- Luke 9:5 (Pym 112, 14767). -/
def v1_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Chi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Nu, .Iota, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Tau, .Iota, .Nu, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 112 ∧ verseTotal .Greek v1_12 = 14767 := ⟨rfl, rfl⟩

/-- Luke 9:6 (Pym 72, 7587). -/
def v1_13 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 72 ∧ verseTotal .Greek v1_13 = 7587 := ⟨rfl, rfl⟩

/-- Luke 9:7 (Pym 97, 9937). -/
def v1_14 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Pi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 97 ∧ verseTotal .Greek v1_14 = 9937 := ⟨rfl, rfl⟩

/-- Luke 9:8 (Pym 60, 9314). -/
def v1_15 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Alpha, .Lambda, .Lambda, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 60 ∧ verseTotal .Greek v1_15 = 9314 := ⟨rfl, rfl⟩

/-- Luke 9:9 (Pym 87, 10407). -/
def v1_16 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 87 ∧ verseTotal .Greek v1_16 = 10407 := ⟨rfl, rfl⟩

/-- Luke 9:10 (Pym 114, 12678). -/
def v1_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 114 ∧ verseTotal .Greek v1_17 = 12678 := ⟨rfl, rfl⟩

/-- Luke 9:11 (Pym 120, 13165). -/
def v1_18 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Alpha, .Tau, .Omicron]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 120 ∧ verseTotal .Greek v1_18 = 13165 := ⟨rfl, rfl⟩

/-- Luke 9:12 (Pym 161, 20182). -/
def v1_19 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Lambda, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Iota, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 161 ∧ verseTotal .Greek v1_19 = 20182 := ⟨rfl, rfl⟩

/-- Luke 9:13 (Pym 148, 15357). -/
def v1_20 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Rho, .Tau, .Omicron, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Chi, .Theta, .Upsilon, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Iota],
    [.Mu, .Eta, .Tau, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 148 ∧ verseTotal .Greek v1_20 = 15357 := ⟨rfl, rfl⟩

/-- Luke 9:14 (Pym 99, 10974). -/
def v1_21 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Nu, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 99 ∧ verseTotal .Greek v1_21 = 10974 := ⟨rfl, rfl⟩

/-- Luke 9:15 (Pym 36, 3376). -/
def v1_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 36 ∧ verseTotal .Greek v1_22 = 3376 := ⟨rfl, rfl⟩

/-- Luke 9:16 (Pym 125, 15779). -/
def v1_23 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 125 ∧ verseTotal .Greek v1_23 = 15779 := ⟨rfl, rfl⟩

/-- Luke 9:17 (Pym 78, 8635). -/
def v1_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 78 ∧ verseTotal .Greek v1_24 = 8635 := ⟨rfl, rfl⟩

/-- Luke 9:18 (Pym 116, 13759). -/
def v1_25 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 116 ∧ verseTotal .Greek v1_25 = 13759 := ⟨rfl, rfl⟩

/-- Luke 9:19 (Pym 89, 9256). -/
def v1_26 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 89 ∧ verseTotal .Greek v1_26 = 9256 := ⟨rfl, rfl⟩

/-- Luke 9:20 (Pym 77, 7057). -/
def v1_27 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 77 ∧ verseTotal .Greek v1_27 = 7057 := ⟨rfl, rfl⟩

/-- Luke 9:21 (Pym 47, 3569). -/
def v1_28 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 47 ∧ verseTotal .Greek v1_28 = 3569 := ⟨rfl, rfl⟩

/-- Luke 9:22 (Pym 139, 13994). -/
def v1_29 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 139 ∧ verseTotal .Greek v1_29 = 13994 := ⟨rfl, rfl⟩

/-- Luke 9:23 (Pym 108, 12613). -/
def v1_30 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota, .Tau, .Omega],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 108 ∧ verseTotal .Greek v1_30 = 12613 := ⟨rfl, rfl⟩

/-- Luke 9:24 (Pym 92, 13805). -/
def v1_31 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 92 ∧ verseTotal .Greek v1_31 = 13805 := ⟨rfl, rfl⟩

/-- Luke 9:25 (Pym 69, 7532). -/
def v1_32 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Eta],
    [.Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 69 ∧ verseTotal .Greek v1_32 = 7532 := ⟨rfl, rfl⟩

/-- Luke 9:26 (Pym 125, 17059). -/
def v1_33 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 125 ∧ verseTotal .Greek v1_33 = 17059 := ⟨rfl, rfl⟩

/-- Luke 9:27 (Pym 95, 14558). -/
def v1_34 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 95 ∧ verseTotal .Greek v1_34 = 14558 := ⟨rfl, rfl⟩

/-- Luke 9:28 (Pym 108, 12557). -/
def v1_35 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 108 ∧ verseTotal .Greek v1_35 = 12557 := ⟨rfl, rfl⟩

/-- Luke 9:29 (Pym 95, 13820). -/
def v1_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Tau, .Omega, .Nu]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 95 ∧ verseTotal .Greek v1_36 = 13820 := ⟨rfl, rfl⟩

/-- Luke 9:30 (Pym 55, 6918). -/
def v1_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_37_pair : verseCount .Greek v1_37 = 55 ∧ verseTotal .Greek v1_37 = 6918 := ⟨rfl, rfl⟩

/-- Luke 9:31 (Pym 64, 5250). -/
def v1_38 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Delta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_38_pair : verseCount .Greek v1_38 = 64 ∧ verseTotal .Greek v1_38 = 5250 := ⟨rfl, rfl⟩

/-- Luke 9:32 (Pym 110, 14661). -/
def v1_39 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Beta, .Epsilon, .Beta, .Alpha, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Nu, .Omega],
    [.Delta, .Iota, .Alpha, .Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_39_pair : verseCount .Greek v1_39 = 110 ∧ verseTotal .Greek v1_39 = 14661 := ⟨rfl, rfl⟩

/-- Luke 9:33 (Pym 162, 17081). -/
def v1_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Eta, .Lambda, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_40_pair : verseCount .Greek v1_40 = 162 ∧ verseTotal .Greek v1_40 = 17081 := ⟨rfl, rfl⟩

/-- Luke 9:34 (Pym 96, 10664). -/
def v1_41 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Iota, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .Nu]
  ]
theorem v1_41_pair : verseCount .Greek v1_41 = 96 ∧ verseTotal .Greek v1_41 = 10664 := ⟨rfl, rfl⟩

/-- Luke 9:35 (Pym 76, 9237). -/
def v1_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Lambda, .Epsilon, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_42_pair : verseCount .Greek v1_42 = 76 ∧ verseTotal .Greek v1_42 = 9237 := ⟨rfl, rfl⟩

/-- Luke 9:36 (Pym 110, 10717). -/
def v1_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Iota, .Gamma, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Nu]
  ]
theorem v1_43_pair : verseCount .Greek v1_43 = 110 ∧ verseTotal .Greek v1_43 = 10717 := ⟨rfl, rfl⟩

/-- Luke 9:37 (Pym 71, 10651). -/
def v1_44 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal]
  ]
theorem v1_44_pair : verseCount .Greek v1_44 = 71 ∧ verseTotal .Greek v1_44 = 10651 := ⟨rfl, rfl⟩

/-- Luke 9:38 (Pym 94, 9027). -/
def v1_45 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_45_pair : verseCount .Greek v1_45 = 94 ∧ verseTotal .Greek v1_45 = 9027 := ⟨rfl, rfl⟩

/-- Luke 9:39 (Pym 106, 11400). -/
def v1_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Iota, .Phi, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Phi, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Gamma, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Chi, .Omega, .Rho, .Epsilon, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Beta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_46_pair : verseCount .Greek v1_46 = 106 ∧ verseTotal .Greek v1_46 = 11400 := ⟨rfl, rfl⟩

/-- Luke 9:40 (Pym 55, 6357). -/
def v1_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Eta, .Theta, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_47_pair : verseCount .Greek v1_47 = 55 ∧ verseTotal .Greek v1_47 = 6357 := ⟨rfl, rfl⟩

/-- Luke 9:41 (Pym 110, 11468). -/
def v1_48 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_48_pair : verseCount .Greek v1_48 = 110 ∧ verseTotal .Greek v1_48 = 11468 := ⟨rfl, rfl⟩

/-- Luke 9:42 (Pym 145, 17988). -/
def v1_49 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Rho, .Eta, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_49_pair : verseCount .Greek v1_49 = 145 ∧ verseTotal .Greek v1_49 = 17988 := ⟨rfl, rfl⟩

/-- Luke 9:43 (Pym 105, 11376). -/
def v1_50 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_50_pair : verseCount .Greek v1_50 = 105 ∧ verseTotal .Greek v1_50 = 11376 := ⟨rfl, rfl⟩

/-- Luke 9:44 (Pym 93, 14038). -/
def v1_51 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v1_51_pair : verseCount .Greek v1_51 = 93 ∧ verseTotal .Greek v1_51 = 14038 := ⟨rfl, rfl⟩

/-- Luke 9:45 (Pym 113, 14261). -/
def v1_52 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Sigma, .Theta, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_52_pair : verseCount .Greek v1_52 = 113 ∧ verseTotal .Greek v1_52 = 14261 := ⟨rfl, rfl⟩

/-- Luke 9:46 (Pym 50, 5417). -/
def v1_53 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Eta],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_53_pair : verseCount .Greek v1_53 = 50 ∧ verseTotal .Greek v1_53 = 5417 := ⟨rfl, rfl⟩

/-- Luke 9:47 (Pym 81, 9303). -/
def v1_54 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_54_pair : verseCount .Greek v1_54 = 81 ∧ verseTotal .Greek v1_54 = 9303 := ⟨rfl, rfl⟩

/-- Luke 9:48 (Pym 152, 15925). -/
def v1_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal]
  ]
theorem v1_55_pair : verseCount .Greek v1_55 = 152 ∧ verseTotal .Greek v1_55 = 15925 := ⟨rfl, rfl⟩

/-- Luke 9:49 (Pym 114, 10995). -/
def v1_56 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v1_56_pair : verseCount .Greek v1_56 = 114 ∧ verseTotal .Greek v1_56 = 10995 := ⟨rfl, rfl⟩

/-- Luke 9:50 (Pym 65, 9185). -/
def v1_57 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_57_pair : verseCount .Greek v1_57 = 65 ∧ verseTotal .Greek v1_57 = 9185 := ⟨rfl, rfl⟩

/-- Luke 9:51 (Pym 106, 13948). -/
def v1_58 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Mu, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Lambda, .Eta, .Mu, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_58_pair : verseCount .Greek v1_58 = 106 ∧ verseTotal .Greek v1_58 = 13948 := ⟨rfl, rfl⟩

/-- Luke 9:52 (Pym 91, 12060). -/
def v1_59 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_59_pair : verseCount .Greek v1_59 = 91 ∧ verseTotal .Greek v1_59 = 12060 := ⟨rfl, rfl⟩

/-- Luke 9:53 (Pym 63, 7285). -/
def v1_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_60_pair : verseCount .Greek v1_60 = 63 ∧ verseTotal .Greek v1_60 = 7285 := ⟨rfl, rfl⟩

/-- Luke 9:54 (Pym 100, 10760). -/
def v1_61 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Lambda, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_61_pair : verseCount .Greek v1_61 = 100 ∧ verseTotal .Greek v1_61 = 10760 := ⟨rfl, rfl⟩

/-- Luke 9:55 (Pym 26, 3009). -/
def v1_62 : VerseOf .Greek := [
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_62_pair : verseCount .Greek v1_62 = 26 ∧ verseTotal .Greek v1_62 = 3009 := ⟨rfl, rfl⟩

/-- Luke 9:56 (Pym 28, 2553). -/
def v1_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu]
  ]
theorem v1_63_pair : verseCount .Greek v1_63 = 28 ∧ verseTotal .Greek v1_63 = 2553 := ⟨rfl, rfl⟩

/-- Luke 9:57 (Pym 69, 9778). -/
def v1_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Rho, .Chi, .Eta]
  ]
theorem v1_64_pair : verseCount .Greek v1_64 = 69 ∧ verseTotal .Greek v1_64 = 9778 := ⟨rfl, rfl⟩

/-- Luke 9:58 (Pym 121, 17380). -/
def v1_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota],
    [.Alpha, .Lambda, .Omega, .Pi, .Epsilon, .Kappa, .Epsilon, .SigmaFinal],
    [.Phi, .Omega, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta]
  ]
theorem v1_65_pair : verseCount .Greek v1_65 = 121 ∧ verseTotal .Greek v1_65 = 17380 := ⟨rfl, rfl⟩

/-- Luke 9:59 (Pym 86, 8171). -/
def v1_66 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_66_pair : verseCount .Greek v1_66 = 86 ∧ verseTotal .Greek v1_66 = 8171 := ⟨rfl, rfl⟩

/-- Luke 9:60 (Pym 87, 11869). -/
def v1_67 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Alpha, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_67_pair : verseCount .Greek v1_67 = 87 ∧ verseTotal .Greek v1_67 = 11869 := ⟨rfl, rfl⟩

/-- Luke 9:61 (Pym 83, 8820). -/
def v1_68 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_68_pair : verseCount .Greek v1_68 = 83 ∧ verseTotal .Greek v1_68 = 8820 := ⟨rfl, rfl⟩

/-- Luke 9:62 (Pym 93, 10683). -/
def v1_69 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Pi],
    [.Alpha, .Rho, .Omicron, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_69_pair : verseCount .Greek v1_69 = 93 ∧ verseTotal .Greek v1_69 = 10683 := ⟨rfl, rfl⟩

/-- Luke 10:1 (Pym 138, 14808). -/
def v1_70 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_70_pair : verseCount .Greek v1_70 = 138 ∧ verseTotal .Greek v1_70 = 14808 := ⟨rfl, rfl⟩

/-- Luke 10:2 (Pym 118, 12558). -/
def v1_71 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota],
    [.Delta, .Epsilon, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_71_pair : verseCount .Greek v1_71 = 118 ∧ verseTotal .Greek v1_71 = 12558 := ⟨rfl, rfl⟩

/-- Luke 10:3 (Pym 42, 7187). -/
def v1_72 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Rho, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Lambda, .Upsilon, .Kappa, .Omega, .Nu]
  ]
theorem v1_72_pair : verseCount .Greek v1_72 = 42 ∧ verseTotal .Greek v1_72 = 7187 := ⟨rfl, rfl⟩

/-- Luke 10:4 (Pym 68, 4369). -/
def v1_73 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Eta, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_73_pair : verseCount .Greek v1_73 = 68 ∧ verseTotal .Greek v1_73 = 4369 := ⟨rfl, rfl⟩

/-- Luke 10:5 (Pym 52, 6860). -/
def v1_74 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v1_74_pair : verseCount .Greek v1_74 = 52 ∧ verseTotal .Greek v1_74 = 6860 := ⟨rfl, rfl⟩

/-- Luke 10:6 (Pym 76, 6377). -/
def v1_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Pi, .Alpha, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Gamma, .Epsilon],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Mu, .Psi, .Epsilon, .Iota]
  ]
theorem v1_75_pair : verseCount .Greek v1_75 = 76 ∧ verseTotal .Greek v1_75 = 6377 := ⟨rfl, rfl⟩

/-- Luke 10:7 (Pym 111, 10596). -/
def v1_76 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Xi],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu]
  ]
theorem v1_76_pair : verseCount .Greek v1_76 = 111 ∧ verseTotal .Greek v1_76 = 10596 := ⟨rfl, rfl⟩

/-- Luke 10:8 (Pym 65, 6116). -/
def v1_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Chi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_77_pair : verseCount .Greek v1_77 = 65 ∧ verseTotal .Greek v1_77 = 6116 := ⟨rfl, rfl⟩

/-- Luke 10:9 (Pym 75, 7281). -/
def v1_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_78_pair : verseCount .Greek v1_78 = 75 ∧ verseTotal .Greek v1_78 = 7281 := ⟨rfl, rfl⟩

/-- Luke 10:10 (Pym 74, 7017). -/
def v1_79 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Chi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_79_pair : verseCount .Greek v1_79 = 74 ∧ verseTotal .Greek v1_79 = 7017 := ⟨rfl, rfl⟩

/-- Luke 10:11 (Pym 119, 12708). -/
def v1_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Nu, .Iota, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Mu, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_80_pair : verseCount .Greek v1_80 = 119 ∧ verseTotal .Greek v1_80 = 12708 := ⟨rfl, rfl⟩

/-- Luke 10:12 (Pym 64, 5093). -/
def v1_81 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v1_81_pair : verseCount .Greek v1_81 = 64 ∧ verseTotal .Greek v1_81 = 5093 := ⟨rfl, rfl⟩

/-- Luke 10:13 (Pym 127, 11006). -/
def v1_82 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Chi, .Omicron, .Rho, .Alpha, .Zeta, .Iota, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Kappa, .Kappa, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Omicron, .Delta, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_82_pair : verseCount .Greek v1_82 = 127 ∧ verseTotal .Greek v1_82 = 11006 := ⟨rfl, rfl⟩

/-- Luke 10:14 (Pym 48, 5576). -/
def v1_83 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_83_pair : verseCount .Greek v1_83 = 48 ∧ verseTotal .Greek v1_83 = 5576 := ⟨rfl, rfl⟩

/-- Luke 10:15 (Pym 57, 9095). -/
def v1_84 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Mu, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Sigma, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Eta]
  ]
theorem v1_84_pair : verseCount .Greek v1_84 = 57 ∧ verseTotal .Greek v1_84 = 9095 := ⟨rfl, rfl⟩

/-- Luke 10:16 (Pym 79, 9146). -/
def v1_85 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Theta, .Epsilon, .Tau, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Theta, .Epsilon, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v1_85_pair : verseCount .Greek v1_85 = 79 ∧ verseTotal .Greek v1_85 = 9146 := ⟨rfl, rfl⟩

/-- Luke 10:17 (Pym 92, 9979). -/
def v1_86 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_86_pair : verseCount .Greek v1_86 = 92 ∧ verseTotal .Greek v1_86 = 9979 := ⟨rfl, rfl⟩

/-- Luke 10:18 (Pym 60, 7934). -/
def v1_87 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_87_pair : verseCount .Greek v1_87 = 60 ∧ verseTotal .Greek v1_87 = 7934 := ⟨rfl, rfl⟩

/-- Luke 10:19 (Pym 108, 13205). -/
def v1_88 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Omicron, .Phi, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Eta]
  ]
theorem v1_88_pair : verseCount .Greek v1_88 = 108 ∧ verseTotal .Greek v1_88 = 13205 := ⟨rfl, rfl⟩

/-- Luke 10:20 (Pym 98, 12367). -/
def v1_89 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_89_pair : verseCount .Greek v1_89 = 98 ∧ verseTotal .Greek v1_89 = 12367 := ⟨rfl, rfl⟩

/-- Luke 10:21 (Pym 193, 25531). -/
def v1_90 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_90_pair : verseCount .Greek v1_90 = 193 ∧ verseTotal .Greek v1_90 = 25531 := ⟨rfl, rfl⟩

/-- Luke 10:22 (Pym 127, 13924). -/
def v1_91 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .Iota]
  ]
theorem v1_91_pair : verseCount .Greek v1_91 = 127 ∧ verseTotal .Greek v1_91 = 13924 := ⟨rfl, rfl⟩

/-- Luke 10:23 (Pym 76, 6184). -/
def v1_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_92_pair : verseCount .Greek v1_92 = 76 ∧ verseTotal .Greek v1_92 = 6184 := ⟨rfl, rfl⟩

/-- Luke 10:24 (Pym 107, 8539). -/
def v1_93 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_93_pair : verseCount .Greek v1_93 = 107 ∧ verseTotal .Greek v1_93 = 8539 := ⟨rfl, rfl⟩

/-- Luke 10:25 (Pym 83, 9242). -/
def v1_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omega]
  ]
theorem v1_94_pair : verseCount .Greek v1_94 = 83 ∧ verseTotal .Greek v1_94 = 9242 := ⟨rfl, rfl⟩

/-- Luke 10:26 (Pym 51, 6858). -/
def v1_95 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_95_pair : verseCount .Greek v1_95 = 51 ∧ verseTotal .Greek v1_95 = 6858 := ⟨rfl, rfl⟩

/-- Luke 10:27 (Pym 142, 15188). -/
def v1_96 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Xi],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_96_pair : verseCount .Greek v1_96 = 142 ∧ verseTotal .Greek v1_96 = 15188 := ⟨rfl, rfl⟩

/-- Luke 10:28 (Pym 42, 4841). -/
def v1_97 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Rho, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Sigma, .Eta]
  ]
theorem v1_97_pair : verseCount .Greek v1_97 = 42 ∧ verseTotal .Greek v1_97 = 4841 := ⟨rfl, rfl⟩

/-- Luke 10:29 (Pym 62, 6677). -/
def v1_98 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu]
  ]
theorem v1_98_pair : verseCount .Greek v1_98 = 62 ∧ verseTotal .Greek v1_98 = 6677 := ⟨rfl, rfl⟩

/-- Luke 10:30 (Pym 144, 13458). -/
def v1_99 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Theta, .Alpha, .Nu, .Eta]
  ]
theorem v1_99_pair : verseCount .Greek v1_99 = 144 ∧ verseTotal .Greek v1_99 = 13458 := ⟨rfl, rfl⟩

/-- Luke 10:31 (Pym 71, 6884). -/
def v1_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Alpha, .Rho, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_100_pair : verseCount .Greek v1_100 = 71 ∧ verseTotal .Greek v1_100 = 6884 := ⟨rfl, rfl⟩

/-- Luke 10:32 (Pym 54, 5928). -/
def v1_101 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Alpha, .Rho, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_101_pair : verseCount .Greek v1_101 = 54 ∧ verseTotal .Greek v1_101 = 5928 := ⟨rfl, rfl⟩

/-- Luke 10:33 (Pym 52, 6043). -/
def v1_102 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta]
  ]
theorem v1_102_pair : verseCount .Greek v1_102 = 52 ∧ verseTotal .Greek v1_102 = 6043 := ⟨rfl, rfl⟩

/-- Luke 10:34 (Pym 131, 12616). -/
def v1_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Rho, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Chi, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Tau, .Eta, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Delta, .Omicron, .Chi, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_103_pair : verseCount .Greek v1_103 = 131 ∧ verseTotal .Greek v1_103 = 12616 := ⟨rfl, rfl⟩

/-- Luke 10:35 (Pym 124, 14105). -/
def v1_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Delta, .Omicron, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Pi, .Alpha, .Nu, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_104_pair : verseCount .Greek v1_104 = 124 ∧ verseTotal .Greek v1_104 = 14105 := ⟨rfl, rfl⟩

/-- Luke 10:36 (Pym 67, 9588). -/
def v1_105 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_105_pair : verseCount .Greek v1_105 = 67 ∧ verseTotal .Greek v1_105 = 9588 := ⟨rfl, rfl⟩

/-- Luke 10:37 (Pym 72, 8803). -/
def v1_106 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal]
  ]
theorem v1_106_pair : verseCount .Greek v1_106 = 72 ∧ verseTotal .Greek v1_106 = 8803 := ⟨rfl, rfl⟩

/-- Luke 10:38 (Pym 82, 9615). -/
def v1_107 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_107_pair : verseCount .Greek v1_107 = 82 ∧ verseTotal .Greek v1_107 = 9615 := ⟨rfl, rfl⟩

/-- Luke 10:39 (Pym 88, 8051). -/
def v1_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Delta, .Epsilon],
    [.Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Theta, .Epsilon, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_108_pair : verseCount .Greek v1_108 = 88 ∧ verseTotal .Greek v1_108 = 8051 := ⟨rfl, rfl⟩

/-- Luke 10:40 (Pym 137, 9337). -/
def v1_109 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Sigma, .Pi, .Alpha, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Lambda, .Alpha, .Beta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_109_pair : verseCount .Greek v1_109 = 137 ∧ verseTotal .Greek v1_109 = 9337 := ⟨rfl, rfl⟩

/-- Luke 10:41 (Pym 66, 4025). -/
def v1_110 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Alpha, .Zeta, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v1_110_pair : verseCount .Greek v1_110 = 66 ∧ verseTotal .Greek v1_110 = 4025 := ⟨rfl, rfl⟩

/-- Luke 10:42 (Pym 81, 7075). -/
def v1_111 : VerseOf .Greek := [
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Delta, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Alpha, .Iota, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_111_pair : verseCount .Greek v1_111 = 81 ∧ verseTotal .Greek v1_111 = 7075 := ⟨rfl, rfl⟩

/-- Luke 11:1 (Pym 156, 21135). -/
def v1_112 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Tau, .Iota, .Nu, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_112_pair : verseCount .Greek v1_112 = 156 ∧ verseTotal .Greek v1_112 = 21135 := ⟨rfl, rfl⟩

/-- Luke 11:2 (Pym 76, 8761). -/
def v1_113 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Tau, .Omega],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_113_pair : verseCount .Greek v1_113 = 76 ∧ verseTotal .Greek v1_113 = 8761 := ⟨rfl, rfl⟩

/-- Luke 11:3 (Pym 44, 4354). -/
def v1_114 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v1_114_pair : verseCount .Greek v1_114 = 44 ∧ verseTotal .Greek v1_114 = 4354 := ⟨rfl, rfl⟩

/-- Luke 11:4 (Pym 93, 7688). -/
def v1_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Phi, .Iota, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_115_pair : verseCount .Greek v1_115 = 93 ∧ verseTotal .Greek v1_115 = 7688 := ⟨rfl, rfl⟩

/-- Luke 11:5 (Pym 104, 13659). -/
def v1_116 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu, .Upsilon, .Kappa, .Tau, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Epsilon],
    [.Chi, .Rho, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_116_pair : verseCount .Greek v1_116 = 104 ∧ verseTotal .Greek v1_116 = 13659 := ⟨rfl, rfl⟩

/-- Luke 11:6 (Pym 58, 7851). -/
def v1_117 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Xi],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Theta, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_117_pair : verseCount .Greek v1_117 = 58 ∧ verseTotal .Greek v1_117 = 7851 := ⟨rfl, rfl⟩

/-- Luke 11:7 (Pym 126, 10649). -/
def v1_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_118_pair : verseCount .Greek v1_118 = 126 ∧ verseTotal .Greek v1_118 = 10649 := ⟨rfl, rfl⟩

/-- Luke 11:8 (Pym 100, 13810). -/
def v1_119 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Gamma, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Sigma, .Omega, .Nu],
    [.Chi, .Rho, .Eta, .Zeta, .Epsilon, .Iota]
  ]
theorem v1_119_pair : verseCount .Greek v1_119 = 100 ∧ verseTotal .Greek v1_119 = 13810 := ⟨rfl, rfl⟩

/-- Luke 11:9 (Pym 78, 7709). -/
def v1_120 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_120_pair : verseCount .Greek v1_120 = 78 ∧ verseTotal .Greek v1_120 = 7709 := ⟨rfl, rfl⟩

/-- Luke 11:10 (Pym 61, 6580). -/
def v1_121 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Alpha, .Iota, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_121_pair : verseCount .Greek v1_121 = 61 ∧ verseTotal .Greek v1_121 = 6580 := ⟨rfl, rfl⟩

/-- Luke 11:11 (Pym 67, 9911). -/
def v1_122 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Chi, .Theta, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Iota, .Chi, .Theta, .Upsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Phi, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota, .Delta, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_122_pair : verseCount .Greek v1_122 = 67 ∧ verseTotal .Greek v1_122 = 9911 := ⟨rfl, rfl⟩

/-- Luke 11:12 (Pym 34, 4708). -/
def v1_123 : VerseOf .Greek := [
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omega, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Omicron, .Nu]
  ]
theorem v1_123_pair : verseCount .Greek v1_123 = 34 ∧ verseTotal .Greek v1_123 = 4708 := ⟨rfl, rfl⟩

/-- Luke 11:13 (Pym 125, 14206). -/
def v1_124 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_124_pair : verseCount .Greek v1_124 = 125 ∧ verseTotal .Greek v1_124 = 14206 := ⟨rfl, rfl⟩

/-- Luke 11:14 (Pym 91, 9030). -/
def v1_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Omega, .Phi, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Omega, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota]
  ]
theorem v1_125_pair : verseCount .Greek v1_125 = 91 ∧ verseTotal .Greek v1_125 = 9030 := ⟨rfl, rfl⟩

/-- Luke 11:15 (Pym 70, 8022). -/
def v1_126 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v1_126_pair : verseCount .Greek v1_126 = 70 ∧ verseTotal .Greek v1_126 = 8022 := ⟨rfl, rfl⟩

/-- Luke 11:16 (Pym 50, 5058). -/
def v1_127 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_127_pair : verseCount .Greek v1_127 = 50 ∧ verseTotal .Greek v1_127 = 5058 := ⟨rfl, rfl⟩

/-- Luke 11:17 (Pym 104, 10007). -/
def v1_128 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota]
  ]
theorem v1_128_pair : verseCount .Greek v1_128 = 104 ∧ verseTotal .Greek v1_128 = 10007 := ⟨rfl, rfl⟩

/-- Luke 11:18 (Pym 102, 8176). -/
def v1_129 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v1_129_pair : verseCount .Greek v1_129 = 102 ∧ verseTotal .Greek v1_129 = 8176 := ⟨rfl, rfl⟩

/-- Luke 11:19 (Pym 93, 10224). -/
def v1_130 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_130_pair : verseCount .Greek v1_130 = 93 ∧ verseTotal .Greek v1_130 = 10224 := ⟨rfl, rfl⟩

/-- Luke 11:20 (Pym 66, 7032). -/
def v1_131 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omega],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_131_pair : verseCount .Greek v1_131 = 66 ∧ verseTotal .Greek v1_131 = 7032 := ⟨rfl, rfl⟩

/-- Luke 11:21 (Pym 75, 10823). -/
def v1_132 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .Pi, .Lambda, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_132_pair : verseCount .Greek v1_132 = 75 ∧ verseTotal .Greek v1_132 = 10823 := ⟨rfl, rfl⟩

/-- Luke 11:22 (Pym 99, 11528). -/
def v1_133 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Pi, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Phi],
    [.Eta],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Upsilon, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_133_pair : verseCount .Greek v1_133 = 99 ∧ verseTotal .Greek v1_133 = 11528 := ⟨rfl, rfl⟩

/-- Luke 11:23 (Pym 53, 6244). -/
def v1_134 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Eta],
    [.Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v1_134_pair : verseCount .Greek v1_134 = 53 ∧ verseTotal .Greek v1_134 = 6244 := ⟨rfl, rfl⟩

/-- Luke 11:24 (Pym 131, 15222). -/
def v1_135 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Upsilon, .Delta, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Pi, .Omega, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v1_135_pair : verseCount .Greek v1_135 = 131 ∧ verseTotal .Greek v1_135 = 15222 := ⟨rfl, rfl⟩

/-- Luke 11:25 (Pym 42, 3075). -/
def v1_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Epsilon, .Sigma, .Alpha, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_136_pair : verseCount .Greek v1_136 = 42 ∧ verseTotal .Greek v1_136 = 3075 := ⟨rfl, rfl⟩

/-- Luke 11:26 (Pym 138, 15593). -/
def v1_137 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu]
  ]
theorem v1_137_pair : verseCount .Greek v1_137 = 138 ∧ verseTotal .Greek v1_137 = 15593 := ⟨rfl, rfl⟩

/-- Luke 11:27 (Pym 113, 13128). -/
def v1_138 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Sigma, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Eta, .Lambda, .Alpha, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v1_138_pair : verseCount .Greek v1_138 = 113 ∧ verseTotal .Greek v1_138 = 13128 := ⟨rfl, rfl⟩

/-- Luke 11:28 (Pym 66, 7077). -/
def v1_139 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_139_pair : verseCount .Greek v1_139 = 66 ∧ verseTotal .Greek v1_139 = 7077 := ⟨rfl, rfl⟩

/-- Luke 11:29 (Pym 116, 10957). -/
def v1_140 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Theta, .Rho, .Omicron, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Omega, .Nu, .Alpha]
  ]
theorem v1_140_pair : verseCount .Greek v1_140 = 116 ∧ verseTotal .Greek v1_140 = 10957 := ⟨rfl, rfl⟩

/-- Luke 11:30 (Pym 82, 11360). -/
def v1_141 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Iota, .Nu, .Epsilon, .Upsilon, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v1_141_pair : verseCount .Greek v1_141 = 82 ∧ verseTotal .Greek v1_141 = 11360 := ⟨rfl, rfl⟩

/-- Luke 11:31 (Pym 158, 19531). -/
def v1_142 : VerseOf .Greek := [
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Sigma, .Sigma, .Alpha],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v1_142_pair : verseCount .Greek v1_142 = 158 ∧ verseTotal .Greek v1_142 = 19531 := ⟨rfl, rfl⟩

/-- Luke 11:32 (Pym 126, 13001). -/
def v1_143 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Nu, .Iota, .Nu, .Epsilon, .Upsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v1_143_pair : verseCount .Greek v1_143 = 126 ∧ verseTotal .Greek v1_143 = 13001 := ⟨rfl, rfl⟩

/-- Luke 11:33 (Pym 100, 11483). -/
def v1_144 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Nu],
    [.Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Eta, .Nu],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Epsilon, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_144_pair : verseCount .Greek v1_144 = 100 ∧ verseTotal .Greek v1_144 = 11483 := ⟨rfl, rfl⟩

/-- Luke 11:34 (Pym 121, 17196). -/
def v1_145 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v1_145_pair : verseCount .Greek v1_145 = 121 ∧ verseTotal .Greek v1_145 = 17196 := ⟨rfl, rfl⟩

/-- Luke 11:35 (Pym 34, 4953). -/
def v1_146 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Omicron, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_146_pair : verseCount .Greek v1_146 = 34 ∧ verseTotal .Greek v1_146 = 4953 := ⟨rfl, rfl⟩

/-- Luke 11:36 (Pym 95, 15084). -/
def v1_147 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Phi, .Omega, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Phi, .Omega, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Phi, .Omega, .Tau, .Iota, .Zeta, .Eta],
    [.Sigma, .Epsilon]
  ]
theorem v1_147_pair : verseCount .Greek v1_147 = 95 ∧ verseTotal .Greek v1_147 = 15084 := ⟨rfl, rfl⟩

/-- Luke 11:37 (Pym 69, 9736). -/
def v1_148 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Eta],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_148_pair : verseCount .Greek v1_148 = 69 ∧ verseTotal .Greek v1_148 = 9736 := ⟨rfl, rfl⟩

/-- Luke 11:38 (Pym 58, 7712). -/
def v1_149 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_149_pair : verseCount .Greek v1_149 = 58 ∧ verseTotal .Greek v1_149 = 7712 := ⟨rfl, rfl⟩

/-- Luke 11:39 (Pym 121, 12978). -/
def v1_150 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Mu, .Epsilon, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_150_pair : verseCount .Greek v1_150 = 121 ∧ verseTotal .Greek v1_150 = 12978 := ⟨rfl, rfl⟩

/-- Luke 11:40 (Pym 45, 5832). -/
def v1_151 : VerseOf .Greek := [
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_151_pair : verseCount .Greek v1_151 = 45 ∧ verseTotal .Greek v1_151 = 5832 := ⟨rfl, rfl⟩

/-- Luke 11:41 (Pym 54, 4334). -/
def v1_152 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_152_pair : verseCount .Greek v1_152 = 54 ∧ verseTotal .Greek v1_152 = 4334 := ⟨rfl, rfl⟩

/-- Luke 11:42 (Pym 152, 12696). -/
def v1_153 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Eta, .Delta, .Upsilon, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Eta, .Gamma, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Lambda, .Alpha, .Chi, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_153_pair : verseCount .Greek v1_153 = 152 ∧ verseTotal .Greek v1_153 = 12696 := ⟨rfl, rfl⟩

/-- Luke 11:43 (Pym 94, 10720). -/
def v1_154 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_154_pair : verseCount .Greek v1_154 = 94 ∧ verseTotal .Greek v1_154 = 10720 := ⟨rfl, rfl⟩

/-- Luke 11:44 (Pym 76, 8354). -/
def v1_155 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Delta, .Eta, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v1_155_pair : verseCount .Greek v1_155 = 76 ∧ verseTotal .Greek v1_155 = 8354 := ⟨rfl, rfl⟩

/-- Luke 11:45 (Pym 68, 7947). -/
def v1_156 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Beta, .Rho, .Iota, .Zeta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_156_pair : verseCount .Greek v1_156 = 68 ∧ verseTotal .Greek v1_156 = 7947 := ⟨rfl, rfl⟩

/-- Luke 11:46 (Pym 123, 18151). -/
def v1_157 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Alpha],
    [.Delta, .Upsilon, .Sigma, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Kappa, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Psi, .Alpha, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_157_pair : verseCount .Greek v1_157 = 123 ∧ verseTotal .Greek v1_157 = 18151 := ⟨rfl, rfl⟩

/-- Luke 11:47 (Pym 73, 9441). -/
def v1_158 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_158_pair : verseCount .Greek v1_158 = 73 ∧ verseTotal .Greek v1_158 = 9441 := ⟨rfl, rfl⟩

/-- Luke 11:48 (Pym 99, 12419). -/
def v1_159 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v1_159_pair : verseCount .Greek v1_159 = 99 ∧ verseTotal .Greek v1_159 = 12419 := ⟨rfl, rfl⟩

/-- Luke 11:49 (Pym 101, 13700). -/
def v1_160 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_160_pair : verseCount .Greek v1_160 = 101 ∧ verseTotal .Greek v1_160 = 13700 := ⟨rfl, rfl⟩

/-- Luke 11:50 (Pym 83, 10537). -/
def v1_161 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Eta, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Kappa, .Epsilon, .Chi, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_161_pair : verseCount .Greek v1_161 = 83 ∧ verseTotal .Greek v1_161 = 10537 := ⟨rfl, rfl⟩

/-- Luke 11:51 (Pym 119, 14280). -/
def v1_162 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Epsilon, .Lambda],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_162_pair : verseCount .Greek v1_162 = 119 ∧ verseTotal .Greek v1_162 = 14280 := ⟨rfl, rfl⟩

/-- Luke 11:52 (Pym 93, 12175). -/
def v1_163 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_163_pair : verseCount .Greek v1_163 = 93 ∧ verseTotal .Greek v1_163 = 12175 := ⟨rfl, rfl⟩

/-- Luke 11:53 (Pym 103, 9552). -/
def v1_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Delta, .Epsilon, .Iota, .Nu, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omega, .Nu]
  ]
theorem v1_164_pair : verseCount .Greek v1_164 = 103 ∧ verseTotal .Greek v1_164 = 9552 := ⟨rfl, rfl⟩

/-- Luke 11:54 (Pym 45, 6205). -/
def v1_165 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Delta, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Eta, .Rho, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_165_pair : verseCount .Greek v1_165 = 45 ∧ verseTotal .Greek v1_165 = 6205 := ⟨rfl, rfl⟩

/-- Luke 12:1 (Pym 155, 23944). -/
def v1_166 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Iota, .Sigma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_166_pair : verseCount .Greek v1_166 = 155 ∧ verseTotal .Greek v1_166 = 23944 := ⟨rfl, rfl⟩

/-- Luke 12:2 (Pym 70, 7809). -/
def v1_167 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_167_pair : verseCount .Greek v1_167 = 70 ∧ verseTotal .Greek v1_167 = 7809 := ⟨rfl, rfl⟩

/-- Luke 12:3 (Pym 105, 14878). -/
def v1_168 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta],
    [.Omega, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_168_pair : verseCount .Greek v1_168 = 105 ∧ verseTotal .Greek v1_168 = 14878 := ⟨rfl, rfl⟩

/-- Luke 12:4 (Pym 100, 13906). -/
def v1_169 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v1_169_pair : verseCount .Greek v1_169 = 100 ∧ verseTotal .Greek v1_169 = 13906 := ⟨rfl, rfl⟩

/-- Luke 12:5 (Pym 113, 11979). -/
def v1_170 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Mu, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v1_170_pair : verseCount .Greek v1_170 = 113 ∧ verseTotal .Greek v1_170 = 11979 := ⟨rfl, rfl⟩

/-- Luke 12:6 (Pym 84, 11846). -/
def v1_171 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Sigma, .Tau, .Rho, .Omicron, .Upsilon, .Theta, .Iota, .Alpha],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Sigma, .Sigma, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Epsilon, .Lambda, .Eta, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_171_pair : verseCount .Greek v1_171 = 84 ∧ verseTotal .Greek v1_171 = 11846 := ⟨rfl, rfl⟩

/-- Luke 12:7 (Pym 78, 9487). -/
def v1_172 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Chi, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Eta, .Rho, .Iota, .Theta, .Mu, .Eta, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Omicron, .Upsilon, .Theta, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_172_pair : verseCount .Greek v1_172 = 78 ∧ verseTotal .Greek v1_172 = 9487 := ⟨rfl, rfl⟩

/-- Luke 12:8 (Pym 113, 15205). -/
def v1_173 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_173_pair : verseCount .Greek v1_173 = 113 ∧ verseTotal .Greek v1_173 = 15205 := ⟨rfl, rfl⟩

/-- Luke 12:9 (Pym 71, 10088). -/
def v1_174 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_174_pair : verseCount .Greek v1_174 = 71 ∧ verseTotal .Greek v1_174 = 10088 := ⟨rfl, rfl⟩

/-- Luke 12:10 (Pym 98, 12193). -/
def v1_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_175_pair : verseCount .Greek v1_175 = 98 ∧ verseTotal .Greek v1_175 = 12193 := ⟨rfl, rfl⟩

/-- Luke 12:11 (Pym 100, 11739). -/
def v1_176 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Phi, .Epsilon, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Eta],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon]
  ]
theorem v1_176_pair : verseCount .Greek v1_176 = 100 ∧ verseTotal .Greek v1_176 = 11739 := ⟨rfl, rfl⟩

/-- Luke 12:12 (Pym 48, 4072). -/
def v1_177 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v1_177_pair : verseCount .Greek v1_177 = 48 ∧ verseTotal .Greek v1_177 = 4072 := ⟨rfl, rfl⟩

/-- Luke 12:13 (Pym 79, 9703). -/
def v1_178 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v1_178_pair : verseCount .Greek v1_178 = 79 ∧ verseTotal .Greek v1_178 = 9703 := ⟨rfl, rfl⟩

/-- Luke 12:14 (Pym 55, 6774). -/
def v1_179 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_179_pair : verseCount .Greek v1_179 = 55 ∧ verseTotal .Greek v1_179 = 6774 := ⟨rfl, rfl⟩

/-- Luke 12:15 (Pym 111, 16334). -/
def v1_180 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_180_pair : verseCount .Greek v1_180 = 111 ∧ verseTotal .Greek v1_180 = 16334 := ⟨rfl, rfl⟩

/-- Luke 12:16 (Pym 66, 9457). -/
def v1_181 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Phi, .Omicron, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Chi, .Omega, .Rho, .Alpha]
  ]
theorem v1_181_pair : verseCount .Greek v1_181 = 66 ∧ verseTotal .Greek v1_181 = 9457 := ⟨rfl, rfl⟩

/-- Luke 12:17 (Pym 66, 11159). -/
def v1_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_182_pair : verseCount .Greek v1_182 = 66 ∧ verseTotal .Greek v1_182 = 11159 := ⟨rfl, rfl⟩

/-- Luke 12:18 (Pym 99, 10381). -/
def v1_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_183_pair : verseCount .Greek v1_183 = 99 ∧ verseTotal .Greek v1_183 = 10381 := ⟨rfl, rfl⟩

/-- Luke 12:19 (Pym 76, 10229). -/
def v1_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omega],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon],
    [.Pi, .Iota, .Epsilon],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_184_pair : verseCount .Greek v1_184 = 76 ∧ verseTotal .Greek v1_184 = 10229 := ⟨rfl, rfl⟩

/-- Luke 12:20 (Pym 81, 12017). -/
def v1_185 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Rho, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha],
    [.Delta, .Epsilon],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v1_185_pair : verseCount .Greek v1_185 = 81 ∧ verseTotal .Greek v1_185 = 12017 := ⟨rfl, rfl⟩

/-- Luke 12:21 (Pym 40, 7089). -/
def v1_186 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_186_pair : verseCount .Greek v1_186 = 40 ∧ verseTotal .Greek v1_186 = 7089 := ⟨rfl, rfl⟩

/-- Luke 12:22 (Pym 91, 13243). -/
def v1_187 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_187_pair : verseCount .Greek v1_187 = 91 ∧ verseTotal .Greek v1_187 = 13243 := ⟨rfl, rfl⟩

/-- Luke 12:23 (Pym 49, 7598). -/
def v1_188 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_188_pair : verseCount .Greek v1_188 = 49 ∧ verseTotal .Greek v1_188 = 7598 := ⟨rfl, rfl⟩

/-- Luke 12:24 (Pym 135, 16221). -/
def v1_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Nu]
  ]
theorem v1_189_pair : verseCount .Greek v1_189 = 135 ∧ verseTotal .Greek v1_189 = 16221 := ⟨rfl, rfl⟩

/-- Luke 12:25 (Pym 59, 7161). -/
def v1_190 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omega, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Eta, .Chi, .Upsilon, .Nu]
  ]
theorem v1_190_pair : verseCount .Greek v1_190 = 59 ∧ verseTotal .Greek v1_190 = 7161 := ⟨rfl, rfl⟩

/-- Luke 12:26 (Pym 49, 6195). -/
def v1_191 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_191_pair : verseCount .Greek v1_191 = 49 ∧ verseTotal .Greek v1_191 = 6195 := ⟨rfl, rfl⟩

/-- Luke 12:27 (Pym 103, 12891). -/
def v1_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Omicron, .Pi, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Nu, .Eta, .Theta, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_192_pair : verseCount .Greek v1_192 = 103 ∧ verseTotal .Greek v1_192 = 12891 := ⟨rfl, rfl⟩

/-- Luke 12:28 (Pym 103, 10512). -/
def v1_193 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Iota, .Epsilon, .Zeta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Sigma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota]
  ]
theorem v1_193_pair : verseCount .Greek v1_193 = 103 ∧ verseTotal .Greek v1_193 = 10512 := ⟨rfl, rfl⟩

/-- Luke 12:29 (Pym 52, 4805). -/
def v1_194 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Pi, .Iota, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_194_pair : verseCount .Greek v1_194 = 52 ∧ verseTotal .Greek v1_194 = 4805 := ⟨rfl, rfl⟩

/-- Luke 12:30 (Pym 72, 9943). -/
def v1_195 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Eta, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_195_pair : verseCount .Greek v1_195 = 72 ∧ verseTotal .Greek v1_195 = 9943 := ⟨rfl, rfl⟩

/-- Luke 12:31 (Pym 53, 5462). -/
def v1_196 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_196_pair : verseCount .Greek v1_196 = 53 ∧ verseTotal .Greek v1_196 = 5462 := ⟨rfl, rfl⟩

/-- Luke 12:32 (Pym 67, 6823). -/
def v1_197 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Iota, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_197_pair : verseCount .Greek v1_197 = 67 ∧ verseTotal .Greek v1_197 = 6823 := ⟨rfl, rfl⟩

/-- Luke 12:33 (Pym 149, 15046). -/
def v1_198 : VerseOf .Greek := [
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Lambda, .Alpha, .Nu, .Tau, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Epsilon, .Iota]
  ]
theorem v1_198_pair : verseCount .Greek v1_198 = 149 ∧ verseTotal .Greek v1_198 = 15046 := ⟨rfl, rfl⟩

/-- Luke 12:34 (Pym 48, 5658). -/
def v1_199 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v1_199_pair : verseCount .Greek v1_199 = 48 ∧ verseTotal .Greek v1_199 = 5658 := ⟨rfl, rfl⟩

/-- Luke 12:35 (Pym 52, 7092). -/
def v1_200 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v1_200_pair : verseCount .Greek v1_200 = 52 ∧ verseTotal .Greek v1_200 = 7092 := ⟨rfl, rfl⟩

/-- Luke 12:36 (Pym 116, 16028). -/
def v1_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_201_pair : verseCount .Greek v1_201 = 116 ∧ verseTotal .Greek v1_201 = 16028 := ⟨rfl, rfl⟩

/-- Luke 12:37 (Pym 128, 12932). -/
def v1_202 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Lambda, .Iota, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_202_pair : verseCount .Greek v1_202 = 128 ∧ verseTotal .Greek v1_202 = 12932 := ⟨rfl, rfl⟩

/-- Luke 12:38 (Pym 68, 6423). -/
def v1_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota]
  ]
theorem v1_203_pair : verseCount .Greek v1_203 = 68 ∧ verseTotal .Greek v1_203 = 6423 := ⟨rfl, rfl⟩

/-- Luke 12:39 (Pym 95, 11065). -/
def v1_204 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Omega, .Rho, .Alpha],
    [.Omicron],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Delta, .Iota, .Omicron, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_204_pair : verseCount .Greek v1_204 = 95 ∧ verseTotal .Greek v1_204 = 11065 := ⟨rfl, rfl⟩

/-- Luke 12:40 (Pym 61, 7697). -/
def v1_205 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_205_pair : verseCount .Greek v1_205 = 61 ∧ verseTotal .Greek v1_205 = 7697 := ⟨rfl, rfl⟩

/-- Luke 12:41 (Pym 65, 5351). -/
def v1_206 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_206_pair : verseCount .Greek v1_206 = 65 ∧ verseTotal .Greek v1_206 = 5351 := ⟨rfl, rfl⟩

/-- Luke 12:42 (Pym 120, 12518). -/
def v1_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Tau, .Omicron],
    [.Sigma, .Iota, .Tau, .Omicron, .Mu, .Epsilon, .Tau, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v1_207_pair : verseCount .Greek v1_207 = 120 ∧ verseTotal .Greek v1_207 = 12518 := ⟨rfl, rfl⟩

/-- Luke 12:43 (Pym 61, 8180). -/
def v1_208 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_208_pair : verseCount .Greek v1_208 = 61 ∧ verseTotal .Greek v1_208 = 8180 := ⟨rfl, rfl⟩

/-- Luke 12:44 (Pym 59, 8730). -/
def v1_209 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_209_pair : verseCount .Greek v1_209 = 59 ∧ verseTotal .Greek v1_209 = 8730 := ⟨rfl, rfl⟩

/-- Luke 12:45 (Pym 138, 11944). -/
def v1_210 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Upsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Kappa, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_210_pair : verseCount .Greek v1_210 = 138 ∧ verseTotal .Greek v1_210 = 11944 := ⟨rfl, rfl⟩

/-- Luke 12:46 (Pym 117, 14377). -/
def v1_211 : VerseOf .Greek := [
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omega, .Rho, .Alpha],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Chi, .Omicron, .Tau, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Theta, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_211_pair : verseCount .Greek v1_211 = 117 ∧ verseTotal .Greek v1_211 = 14377 := ⟨rfl, rfl⟩

/-- Luke 12:47 (Pym 98, 10017). -/
def v1_212 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_212_pair : verseCount .Greek v1_212 = 98 ∧ verseTotal .Greek v1_212 = 10017 := ⟨rfl, rfl⟩

/-- Luke 12:48 (Pym 128, 13419). -/
def v1_213 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Pi, .Lambda, .Eta, .Gamma, .Omega, .Nu],
    [.Delta, .Alpha, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Omega],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_213_pair : verseCount .Greek v1_213 = 128 ∧ verseTotal .Greek v1_213 = 13419 := ⟨rfl, rfl⟩

/-- Luke 12:49 (Pym 43, 3155). -/
def v1_214 : VerseOf .Greek := [
    [.Pi, .Upsilon, .Rho],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Epsilon, .Iota],
    [.Eta, .Delta, .Eta],
    [.Alpha, .Nu, .Eta, .Phi, .Theta, .Eta]
  ]
theorem v1_214_pair : verseCount .Greek v1_214 = 43 ∧ verseTotal .Greek v1_214 = 3155 := ⟨rfl, rfl⟩

/-- Luke 12:50 (Pym 53, 7608). -/
def v1_215 : VerseOf .Greek := [
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta]
  ]
theorem v1_215_pair : verseCount .Greek v1_215 = 53 ∧ verseTotal .Greek v1_215 = 7608 := ⟨rfl, rfl⟩

/-- Luke 12:51 (Pym 67, 5363). -/
def v1_216 : VerseOf .Greek := [
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Eta],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_216_pair : verseCount .Greek v1_216 = 67 ∧ verseTotal .Greek v1_216 = 5363 := ⟨rfl, rfl⟩

/-- Luke 12:52 (Pym 76, 6855). -/
def v1_217 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_217_pair : verseCount .Greek v1_217 = 76 ∧ verseTotal .Greek v1_217 = 6855 := ⟨rfl, rfl⟩

/-- Luke 12:53 (Pym 126, 11680). -/
def v1_218 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Upsilon, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v1_218_pair : verseCount .Greek v1_218 = 126 ∧ verseTotal .Greek v1_218 = 11680 := ⟨rfl, rfl⟩

/-- Luke 12:54 (Pym 101, 11651). -/
def v1_219 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Mu, .Beta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_219_pair : verseCount .Greek v1_219 = 101 ∧ verseTotal .Greek v1_219 = 11651 := ⟨rfl, rfl⟩

/-- Luke 12:55 (Pym 49, 4673). -/
def v1_220 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Nu, .Omicron, .Tau, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_220_pair : verseCount .Greek v1_220 = 49 ∧ verseTotal .Greek v1_220 = 4673 := ⟨rfl, rfl⟩

/-- Luke 12:56 (Pym 93, 10076). -/
def v1_221 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_221_pair : verseCount .Greek v1_221 = 93 ∧ verseTotal .Greek v1_221 = 10076 := ⟨rfl, rfl⟩

/-- Luke 12:57 (Pym 33, 3902). -/
def v1_222 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v1_222_pair : verseCount .Greek v1_222 = 33 ∧ verseTotal .Greek v1_222 = 3902 := ⟨rfl, rfl⟩

/-- Luke 12:58 (Pym 163, 19565). -/
def v1_223 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Lambda, .Alpha, .Chi, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Upsilon, .Rho, .Eta],
    [.Sigma, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Rho, .Alpha, .Kappa, .Tau, .Omicron, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Alpha, .Kappa, .Tau, .Omega, .Rho],
    [.Sigma, .Epsilon],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu]
  ]
theorem v1_223_pair : verseCount .Greek v1_223 = 163 ∧ verseTotal .Greek v1_223 = 19565 := ⟨rfl, rfl⟩

/-- Luke 12:59 (Pym 52, 6379). -/
def v1_224 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .SigmaFinal]
  ]
theorem v1_224_pair : verseCount .Greek v1_224 = 52 ∧ verseTotal .Greek v1_224 = 6379 := ⟨rfl, rfl⟩

/-- Luke 13:1 (Pym 99, 15809). -/
def v1_225 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Omega, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Iota, .Xi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_225_pair : verseCount .Greek v1_225 = 99 ∧ verseTotal .Greek v1_225 = 15809 := ⟨rfl, rfl⟩

/-- Luke 13:2 (Pym 109, 9937). -/
def v1_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Epsilon, .Pi, .Omicron, .Nu, .Theta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v1_226_pair : verseCount .Greek v1_226 = 109 ∧ verseTotal .Greek v1_226 = 9937 := ⟨rfl, rfl⟩

/-- Luke 13:3 (Pym 50, 5598). -/
def v1_227 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_227_pair : verseCount .Greek v1_227 = 50 ∧ verseTotal .Greek v1_227 = 5598 := ⟨rfl, rfl⟩

/-- Luke 13:4 (Pym 146, 17914). -/
def v1_228 : VerseOf .Greek := [
    [.Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Omicron, .Kappa, .Tau, .Omega],
    [.Epsilon, .Phi],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Upsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Lambda, .Omega, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_228_pair : verseCount .Greek v1_228 = 146 ∧ verseTotal .Greek v1_228 = 17914 := ⟨rfl, rfl⟩

/-- Luke 13:5 (Pym 51, 7109). -/
def v1_229 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_229_pair : verseCount .Greek v1_229 = 51 ∧ verseTotal .Greek v1_229 = 7109 := ⟨rfl, rfl⟩

/-- Luke 13:6 (Pym 104, 12953). -/
def v1_230 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu]
  ]
theorem v1_230_pair : verseCount .Greek v1_230 = 104 ∧ verseTotal .Greek v1_230 = 12953 := ⟨rfl, rfl⟩

/-- Luke 13:7 (Pym 118, 13960). -/
def v1_231 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Kappa, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_231_pair : verseCount .Greek v1_231 = 118 ∧ verseTotal .Greek v1_231 = 13960 := ⟨rfl, rfl⟩

/-- Luke 13:8 (Pym 84, 11919). -/
def v1_232 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Psi, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omega],
    [.Kappa, .Omicron, .Pi, .Rho, .Iota, .Alpha]
  ]
theorem v1_232_pair : verseCount .Greek v1_232 = 84 ∧ verseTotal .Greek v1_232 = 11919 := ⟨rfl, rfl⟩

/-- Luke 13:9 (Pym 50, 3542). -/
def v1_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Gamma, .Epsilon],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_233_pair : verseCount .Greek v1_233 = 50 ∧ verseTotal .Greek v1_233 = 3542 := ⟨rfl, rfl⟩

/-- Luke 13:10 (Pym 43, 5820). -/
def v1_234 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v1_234_pair : verseCount .Greek v1_234 = 43 ∧ verseTotal .Greek v1_234 = 5820 := ⟨rfl, rfl⟩

/-- Luke 13:11 (Pym 93, 10081). -/
def v1_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Eta],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Omicron, .Kappa, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Nu, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .SigmaFinal]
  ]
theorem v1_235_pair : verseCount .Greek v1_235 = 93 ∧ verseTotal .Greek v1_235 = 10081 := ⟨rfl, rfl⟩

/-- Luke 13:12 (Pym 72, 8498). -/
def v1_236 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_236_pair : verseCount .Greek v1_236 = 72 ∧ verseTotal .Greek v1_236 = 8498 := ⟨rfl, rfl⟩

/-- Luke 13:13 (Pym 62, 5865). -/
def v1_237 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Alpha, .Nu, .Omega, .Rho, .Theta, .Omega, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_237_pair : verseCount .Greek v1_237 = 62 ∧ verseTotal .Greek v1_237 = 5865 := ⟨rfl, rfl⟩

/-- Luke 13:14 (Pym 165, 18603). -/
def v1_238 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_238_pair : verseCount .Greek v1_238 = 165 ∧ verseTotal .Greek v1_238 = 18603 := ⟨rfl, rfl⟩

/-- Luke 13:15 (Pym 114, 15143). -/
def v1_239 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Alpha, .Tau, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v1_239_pair : verseCount .Greek v1_239 = 114 ∧ verseTotal .Greek v1_239 = 15143 := ⟨rfl, rfl⟩

/-- Luke 13:16 (Pym 111, 12364). -/
def v1_240 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Epsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Lambda, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_240_pair : verseCount .Greek v1_240 = 111 ∧ verseTotal .Greek v1_240 = 12364 := ⟨rfl, rfl⟩

/-- Luke 13:17 (Pym 117, 14136). -/
def v1_241 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Sigma, .Chi, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_241_pair : verseCount .Greek v1_241 = 117 ∧ verseTotal .Greek v1_241 = 14136 := ⟨rfl, rfl⟩

/-- Luke 13:18 (Pym 58, 6415). -/
def v1_242 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_242_pair : verseCount .Greek v1_242 = 58 ∧ verseTotal .Greek v1_242 = 6415 := ⟨rfl, rfl⟩

/-- Luke 13:19 (Pym 140, 15230). -/
def v1_243 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omega],
    [.Sigma, .Iota, .Nu, .Alpha, .Pi, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Eta, .Pi, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Upsilon, .Xi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_243_pair : verseCount .Greek v1_243 = 140 ∧ verseTotal .Greek v1_243 = 15230 := ⟨rfl, rfl⟩

/-- Luke 13:20 (Pym 43, 4633). -/
def v1_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_244_pair : verseCount .Greek v1_244 = 43 ∧ verseTotal .Greek v1_244 = 4633 := ⟨rfl, rfl⟩

/-- Luke 13:21 (Pym 68, 8812). -/
def v1_245 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Epsilon, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Zeta, .Upsilon, .Mu, .Omega, .Theta, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu]
  ]
theorem v1_245_pair : verseCount .Greek v1_245 = 68 ∧ verseTotal .Greek v1_245 = 8812 := ⟨rfl, rfl⟩

/-- Luke 13:22 (Pym 73, 6461). -/
def v1_246 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_246_pair : verseCount .Greek v1_246 = 73 ∧ verseTotal .Greek v1_246 = 6461 := ⟨rfl, rfl⟩

/-- Luke 13:23 (Pym 56, 6295). -/
def v1_247 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Omega, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_247_pair : verseCount .Greek v1_247 = 56 ∧ verseTotal .Greek v1_247 = 6295 := ⟨rfl, rfl⟩

/-- Luke 13:24 (Pym 88, 9656). -/
def v1_248 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_248_pair : verseCount .Greek v1_248 = 88 ∧ verseTotal .Greek v1_248 = 9656 := ⟨rfl, rfl⟩

/-- Luke 13:25 (Pym 148, 11795). -/
def v1_249 : VerseOf .Greek := [
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_249_pair : verseCount .Greek v1_249 = 148 ∧ verseTotal .Greek v1_249 = 11795 := ⟨rfl, rfl⟩

/-- Luke 13:26 (Pym 75, 6275). -/
def v1_250 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Rho, .Xi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha, .SigmaFinal]
  ]
theorem v1_250_pair : verseCount .Greek v1_250 = 75 ∧ verseTotal .Greek v1_250 = 6275 := ⟨rfl, rfl⟩

/-- Luke 13:27 (Pym 66, 5700). -/
def v1_251 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_251_pair : verseCount .Greek v1_251 = 66 ∧ verseTotal .Greek v1_251 = 5700 := ⟨rfl, rfl⟩

/-- Luke 13:28 (Pym 133, 14697). -/
def v1_252 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Psi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega]
  ]
theorem v1_252_pair : verseCount .Greek v1_252 = 133 ∧ verseTotal .Greek v1_252 = 14697 := ⟨rfl, rfl⟩

/-- Luke 13:29 (Pym 85, 7850). -/
def v1_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Omicron, .Rho, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Lambda, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_253_pair : verseCount .Greek v1_253 = 85 ∧ verseTotal .Greek v1_253 = 7850 := ⟨rfl, rfl⟩

/-- Luke 13:30 (Pym 64, 7620). -/
def v1_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota]
  ]
theorem v1_254_pair : verseCount .Greek v1_254 = 64 ∧ verseTotal .Greek v1_254 = 7620 := ⟨rfl, rfl⟩

/-- Luke 13:31 (Pym 96, 10557). -/
def v1_255 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_255_pair : verseCount .Greek v1_255 = 96 ∧ verseTotal .Greek v1_255 = 10557 := ⟨rfl, rfl⟩

/-- Luke 13:32 (Pym 116, 11414). -/
def v1_256 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Omega, .Pi, .Epsilon, .Kappa, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Tau, .Epsilon, .Lambda, .Omega],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v1_256_pair : verseCount .Greek v1_256 = 116 ∧ verseTotal .Greek v1_256 = 11414 := ⟨rfl, rfl⟩

/-- Luke 13:33 (Pym 92, 8465). -/
def v1_257 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_257_pair : verseCount .Greek v1_257 = 92 ∧ verseTotal .Greek v1_257 = 8465 := ⟨rfl, rfl⟩

/-- Luke 13:34 (Pym 177, 18962). -/
def v1_258 : VerseOf .Greek := [
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Sigma, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Rho, .Nu, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Sigma, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_258_pair : verseCount .Greek v1_258 = 177 ∧ verseTotal .Greek v1_258 = 18962 := ⟨rfl, rfl⟩

/-- Luke 13:35 (Pym 98, 11336). -/
def v1_259 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_259_pair : verseCount .Greek v1_259 = 98 ∧ verseTotal .Greek v1_259 = 11336 := ⟨rfl, rfl⟩

/-- Luke 14:1 (Pym 110, 15085). -/
def v1_260 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_260_pair : verseCount .Greek v1_260 = 110 ∧ verseTotal .Greek v1_260 = 15085 := ⟨rfl, rfl⟩

/-- Luke 14:2 (Pym 43, 5807). -/
def v1_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Upsilon, .Delta, .Rho, .Omega, .Pi, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_261_pair : verseCount .Greek v1_261 = 43 ∧ verseTotal .Greek v1_261 = 5807 := ⟨rfl, rfl⟩

/-- Luke 14:3 (Pym 88, 10660). -/
def v1_262 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Upsilon]
  ]
theorem v1_262_pair : verseCount .Greek v1_262 = 88 ∧ verseTotal .Greek v1_262 = 10660 := ⟨rfl, rfl⟩

/-- Luke 14:4 (Pym 49, 4348). -/
def v1_263 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Sigma, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_263_pair : verseCount .Greek v1_263 = 49 ∧ verseTotal .Greek v1_263 = 4348 := ⟨rfl, rfl⟩

/-- Luke 14:5 (Pym 96, 12078). -/
def v1_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Beta, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Rho, .Epsilon, .Alpha, .Rho],
    [.Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_264_pair : verseCount .Greek v1_264 = 96 ∧ verseTotal .Greek v1_264 = 12078 := ⟨rfl, rfl⟩

/-- Luke 14:6 (Pym 36, 4144). -/
def v1_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_265_pair : verseCount .Greek v1_265 = 36 ∧ verseTotal .Greek v1_265 = 4144 := ⟨rfl, rfl⟩

/-- Luke 14:7 (Pym 85, 10966). -/
def v1_266 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_266_pair : verseCount .Greek v1_266 = 85 ∧ verseTotal .Greek v1_266 = 10966 := ⟨rfl, rfl⟩

/-- Luke 14:8 (Pym 95, 10126). -/
def v1_267 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Iota, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Tau, .Iota, .Mu, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_267_pair : verseCount .Greek v1_267 = 95 ∧ verseTotal .Greek v1_267 = 10126 := ⟨rfl, rfl⟩

/-- Luke 14:9 (Pym 92, 11520). -/
def v1_268 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Rho, .Xi, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v1_268_pair : verseCount .Greek v1_268 = 92 ∧ verseTotal .Greek v1_268 = 11520 := ⟨rfl, rfl⟩

/-- Luke 14:10 (Pym 148, 16237). -/
def v1_269 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Alpha, .Nu, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_269_pair : verseCount .Greek v1_269 = 148 ∧ verseTotal .Greek v1_269 = 16237 := ⟨rfl, rfl⟩

/-- Luke 14:11 (Pym 59, 9942). -/
def v1_270 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Psi, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_270_pair : verseCount .Greek v1_270 = 59 ∧ verseTotal .Greek v1_270 = 9942 := ⟨rfl, rfl⟩

/-- Luke 14:12 (Pym 183, 20740). -/
def v1_271 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Kappa, .Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Gamma, .Epsilon, .Iota, .Tau, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_271_pair : verseCount .Greek v1_271 = 183 ∧ verseTotal .Greek v1_271 = 20740 := ⟨rfl, rfl⟩

/-- Luke 14:13 (Pym 52, 9015). -/
def v1_272 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Omicron, .Chi, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_272_pair : verseCount .Greek v1_272 = 52 ∧ verseTotal .Greek v1_272 = 9015 := ⟨rfl, rfl⟩

/-- Luke 14:14 (Pym 86, 8877). -/
def v1_273 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_273_pair : verseCount .Greek v1_273 = 86 ∧ verseTotal .Greek v1_273 = 8877 := ⟨rfl, rfl⟩

/-- Luke 14:15 (Pym 87, 11335). -/
def v1_274 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_274_pair : verseCount .Greek v1_274 = 87 ∧ verseTotal .Greek v1_274 = 11335 := ⟨rfl, rfl⟩

/-- Luke 14:16 (Pym 58, 5275). -/
def v1_275 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_275_pair : verseCount .Greek v1_275 = 58 ∧ verseTotal .Greek v1_275 = 5275 := ⟨rfl, rfl⟩

/-- Luke 14:17 (Pym 87, 9043). -/
def v1_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_276_pair : verseCount .Greek v1_276 = 87 ∧ verseTotal .Greek v1_276 = 9043 := ⟨rfl, rfl⟩

/-- Luke 14:18 (Pym 116, 13268). -/
def v1_277 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omega],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Chi, .Epsilon],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Tau, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_277_pair : verseCount .Greek v1_277 = 116 ∧ verseTotal .Greek v1_277 = 13268 := ⟨rfl, rfl⟩

/-- Luke 14:19 (Pym 83, 8471). -/
def v1_278 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Zeta, .Epsilon, .Upsilon, .Gamma, .Eta],
    [.Beta, .Omicron, .Omega, .Nu],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Chi, .Epsilon],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Tau, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_278_pair : verseCount .Greek v1_278 = 83 ∧ verseTotal .Greek v1_278 = 8471 := ⟨rfl, rfl⟩

/-- Luke 14:20 (Pym 52, 3674). -/
def v1_279 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Gamma, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_279_pair : verseCount .Greek v1_279 = 52 ∧ verseTotal .Greek v1_279 = 3674 := ⟨rfl, rfl⟩

/-- Luke 14:21 (Pym 193, 27788). -/
def v1_280 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v1_280_pair : verseCount .Greek v1_280 = 193 ∧ verseTotal .Greek v1_280 = 27788 := ⟨rfl, rfl⟩

/-- Luke 14:22 (Pym 52, 4099). -/
def v1_281 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Omicron],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_281_pair : verseCount .Greek v1_281 = 52 ∧ verseTotal .Greek v1_281 = 4099 := ⟨rfl, rfl⟩

/-- Luke 14:23 (Pym 96, 7501). -/
def v1_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Alpha, .Gamma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Theta, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal]
  ]
theorem v1_282_pair : verseCount .Greek v1_282 = 96 ∧ verseTotal .Greek v1_282 = 7501 := ⟨rfl, rfl⟩

/-- Luke 14:24 (Pym 70, 10607). -/
def v1_283 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_283_pair : verseCount .Greek v1_283 = 70 ∧ verseTotal .Greek v1_283 = 10607 := ⟨rfl, rfl⟩

/-- Luke 14:25 (Pym 56, 7698). -/
def v1_284 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_284_pair : verseCount .Greek v1_284 = 56 ∧ verseTotal .Greek v1_284 = 7698 := ⟨rfl, rfl⟩

/-- Luke 14:26 (Pym 152, 17130). -/
def v1_285 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_285_pair : verseCount .Greek v1_285 = 152 ∧ verseTotal .Greek v1_285 = 17130 := ⟨rfl, rfl⟩

/-- Luke 14:27 (Pym 73, 9603). -/
def v1_286 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_286_pair : verseCount .Greek v1_286 = 73 ∧ verseTotal .Greek v1_286 = 9603 := ⟨rfl, rfl⟩

/-- Luke 14:28 (Pym 87, 10484). -/
def v1_287 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Pi, .Upsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Psi, .Eta, .Phi, .Iota, .Zeta, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_287_pair : verseCount .Greek v1_287 = 87 ∧ verseTotal .Greek v1_287 = 10484 := ⟨rfl, rfl⟩

/-- Luke 14:29 (Pym 90, 10829). -/
def v1_288 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Xi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_288_pair : verseCount .Greek v1_288 = 90 ∧ verseTotal .Greek v1_288 = 10829 := ⟨rfl, rfl⟩

/-- Luke 14:30 (Pym 63, 6913). -/
def v1_289 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v1_289_pair : verseCount .Greek v1_289 = 63 ∧ verseTotal .Greek v1_289 = 6913 := ⟨rfl, rfl⟩

/-- Luke 14:31 (Pym 154, 19059). -/
def v1_290 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_290_pair : verseCount .Greek v1_290 = 154 ∧ verseTotal .Greek v1_290 = 19059 := ⟨rfl, rfl⟩

/-- Luke 14:32 (Pym 63, 6944). -/
def v1_291 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Gamma, .Epsilon],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Rho, .Omega],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v1_291_pair : verseCount .Greek v1_291 = 63 ∧ verseTotal .Greek v1_291 = 6944 := ⟨rfl, rfl⟩

/-- Luke 14:33 (Pym 82, 12250). -/
def v1_292 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_292_pair : verseCount .Greek v1_292 = 82 ∧ verseTotal .Greek v1_292 = 12250 := ⟨rfl, rfl⟩

/-- Luke 14:34 (Pym 52, 4758). -/
def v1_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Omega, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Rho, .Tau, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_293_pair : verseCount .Greek v1_293 = 52 ∧ verseTotal .Greek v1_293 = 4758 := ⟨rfl, rfl⟩

/-- Luke 14:35 (Pym 74, 10983). -/
def v1_294 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v1_294_pair : verseCount .Greek v1_294 = 74 ∧ verseTotal .Greek v1_294 = 10983 := ⟨rfl, rfl⟩

/-- Luke 15:1 (Pym 61, 7524). -/
def v1_295 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_295_pair : verseCount .Greek v1_295 = 61 ∧ verseTotal .Greek v1_295 = 7524 := ⟨rfl, rfl⟩

/-- Luke 15:2 (Pym 97, 10055). -/
def v1_296 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_296_pair : verseCount .Greek v1_296 = 97 ∧ verseTotal .Greek v1_296 = 10055 := ⟨rfl, rfl⟩

/-- Luke 15:3 (Pym 40, 4627). -/
def v1_297 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v1_297_pair : verseCount .Greek v1_297 = 40 ∧ verseTotal .Greek v1_297 = 4627 := ⟨rfl, rfl⟩

/-- Luke 15:4 (Pym 128, 16175). -/
def v1_298 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu, .Nu, .Epsilon, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_298_pair : verseCount .Greek v1_298 = 128 ∧ verseTotal .Greek v1_298 = 16175 := ⟨rfl, rfl⟩

/-- Luke 15:5 (Pym 41, 7375). -/
def v1_299 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v1_299_pair : verseCount .Greek v1_299 = 41 ∧ verseTotal .Greek v1_299 = 7375 := ⟨rfl, rfl⟩

/-- Luke 15:6 (Pym 106, 14084). -/
def v1_300 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Iota, .Tau, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_300_pair : verseCount .Greek v1_300 = 106 ∧ verseTotal .Greek v1_300 = 14084 := ⟨rfl, rfl⟩

/-- Luke 15:7 (Pym 118, 15801). -/
def v1_301 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Nu, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu, .Nu, .Epsilon, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_301_pair : verseCount .Greek v1_301 = 118 ∧ verseTotal .Greek v1_301 = 15801 := ⟨rfl, rfl⟩

/-- Luke 15:8 (Pym 103, 11711). -/
def v1_302 : VerseOf .Greek := [
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Rho, .Alpha, .Chi, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Delta, .Rho, .Alpha, .Chi, .Mu, .Eta, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Pi, .Tau, .Epsilon, .Iota],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta]
  ]
theorem v1_302_pair : verseCount .Greek v1_302 = 103 ∧ verseTotal .Greek v1_302 = 11711 := ⟨rfl, rfl⟩

/-- Luke 15:9 (Pym 83, 9575). -/
def v1_303 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Iota, .Tau, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Rho, .Alpha, .Chi, .Mu, .Eta, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Alpha]
  ]
theorem v1_303_pair : verseCount .Greek v1_303 = 83 ∧ verseTotal .Greek v1_303 = 9575 := ⟨rfl, rfl⟩

/-- Luke 15:10 (Pym 73, 12078). -/
def v1_304 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Nu, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Iota]
  ]
theorem v1_304_pair : verseCount .Greek v1_304 = 73 ∧ verseTotal .Greek v1_304 = 12078 := ⟨rfl, rfl⟩

/-- Luke 15:11 (Pym 31, 4203). -/
def v1_305 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_305_pair : verseCount .Greek v1_305 = 31 ∧ verseTotal .Greek v1_305 = 4203 := ⟨rfl, rfl⟩

/-- Luke 15:12 (Pym 88, 9981). -/
def v1_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu]
  ]
theorem v1_306_pair : verseCount .Greek v1_306 = 88 ∧ verseTotal .Greek v1_306 = 9981 := ⟨rfl, rfl⟩

/-- Luke 15:13 (Pym 113, 14453). -/
def v1_307 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Delta, .Eta, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu],
    [.Alpha, .Sigma, .Omega, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_307_pair : verseCount .Greek v1_307 = 113 ∧ verseTotal .Greek v1_307 = 14453 := ⟨rfl, rfl⟩

/-- Luke 15:14 (Pym 86, 9836). -/
def v1_308 : VerseOf .Greek := [
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_308_pair : verseCount .Greek v1_308 = 86 ∧ verseTotal .Greek v1_308 = 9836 := ⟨rfl, rfl⟩

/-- Luke 15:15 (Pym 95, 12826). -/
def v1_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Nu, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Chi, .Omicron, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_309_pair : verseCount .Greek v1_309 = 95 ∧ verseTotal .Greek v1_309 = 12826 := ⟨rfl, rfl⟩

/-- Luke 15:16 (Pym 82, 10012). -/
def v1_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Iota, .Omega, .Nu],
    [.Omega, .Nu],
    [.Eta, .Sigma, .Theta, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Chi, .Omicron, .Iota, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_310_pair : verseCount .Greek v1_310 = 82 ∧ verseTotal .Greek v1_310 = 10012 := ⟨rfl, rfl⟩

/-- Luke 15:17 (Pym 82, 11117). -/
def v1_311 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Pi, .Omicron, .Sigma, .Omicron, .Iota],
    [.Mu, .Iota, .Sigma, .Theta, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Iota, .Mu, .Omega],
    [.Omega, .Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v1_311_pair : verseCount .Greek v1_311 = 82 ∧ verseTotal .Greek v1_311 = 11117 := ⟨rfl, rfl⟩

/-- Luke 15:18 (Pym 81, 10230). -/
def v1_312 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_312_pair : verseCount .Greek v1_312 = 81 ∧ verseTotal .Greek v1_312 = 10230 := ⟨rfl, rfl⟩

/-- Luke 15:19 (Pym 57, 7225). -/
def v1_313 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_313_pair : verseCount .Greek v1_313 = 57 ∧ verseTotal .Greek v1_313 = 7225 := ⟨rfl, rfl⟩

/-- Luke 15:20 (Pym 150, 16636). -/
def v1_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Iota, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_314_pair : verseCount .Greek v1_314 = 150 ∧ verseTotal .Greek v1_314 = 16636 := ⟨rfl, rfl⟩

/-- Luke 15:21 (Pym 84, 9304). -/
def v1_315 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_315_pair : verseCount .Greek v1_315 = 84 ∧ verseTotal .Greek v1_315 = 9304 := ⟨rfl, rfl⟩

/-- Luke 15:22 (Pym 134, 16639). -/
def v1_316 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v1_316_pair : verseCount .Greek v1_316 = 134 ∧ verseTotal .Greek v1_316 = 16639 := ⟨rfl, rfl⟩

/-- Luke 15:23 (Pym 57, 8186). -/
def v1_317 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Sigma, .Chi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Epsilon, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v1_317_pair : verseCount .Greek v1_317 = 57 ∧ verseTotal .Greek v1_317 = 8186 := ⟨rfl, rfl⟩

/-- Luke 15:24 (Pym 76, 8078). -/
def v1_318 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_318_pair : verseCount .Greek v1_318 = 76 ∧ verseTotal .Greek v1_318 = 8078 := ⟨rfl, rfl⟩

/-- Luke 15:25 (Pym 84, 11953). -/
def v1_319 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omicron, .Rho, .Omega, .Nu]
  ]
theorem v1_319_pair : verseCount .Greek v1_319 = 84 ∧ verseTotal .Greek v1_319 = 11953 := ⟨rfl, rfl⟩

/-- Luke 15:26 (Pym 52, 5610). -/
def v1_320 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_320_pair : verseCount .Greek v1_320 = 52 ∧ verseTotal .Greek v1_320 = 5610 := ⟨rfl, rfl⟩

/-- Luke 15:27 (Pym 94, 11107). -/
def v1_321 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Sigma, .Chi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Epsilon, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu]
  ]
theorem v1_321_pair : verseCount .Greek v1_321 = 94 ∧ verseTotal .Greek v1_321 = 11107 := ⟨rfl, rfl⟩

/-- Luke 15:28 (Pym 64, 5862). -/
def v1_322 : VerseOf .Greek := [
    [.Omega, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_322_pair : verseCount .Greek v1_322 = 64 ∧ verseTotal .Greek v1_322 = 5862 := ⟨rfl, rfl⟩

/-- Luke 15:29 (Pym 136, 18227). -/
def v1_323 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Iota, .Phi, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Omega]
  ]
theorem v1_323_pair : verseCount .Greek v1_323 = 136 ∧ verseTotal .Greek v1_323 = 18227 := ⟨rfl, rfl⟩

/-- Luke 15:30 (Pym 80, 12511). -/
def v1_324 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Alpha, .Gamma, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Rho, .Nu, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Theta, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Epsilon, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Sigma, .Chi, .Omicron, .Nu]
  ]
theorem v1_324_pair : verseCount .Greek v1_324 = 80 ∧ verseTotal .Greek v1_324 = 12511 := ⟨rfl, rfl⟩

/-- Luke 15:31 (Pym 56, 6082). -/
def v1_325 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Sigma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_325_pair : verseCount .Greek v1_325 = 56 ∧ verseTotal .Greek v1_325 = 6082 := ⟨rfl, rfl⟩

/-- Luke 15:32 (Pym 83, 8347). -/
def v1_326 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta]
  ]
theorem v1_326_pair : verseCount .Greek v1_326 = 83 ∧ verseTotal .Greek v1_326 = 8347 := ⟨rfl, rfl⟩

/-- Luke 16:1 (Pym 113, 14519). -/
def v1_327 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_327_pair : verseCount .Greek v1_327 = 113 ∧ verseTotal .Greek v1_327 = 14519 := ⟨rfl, rfl⟩

/-- Luke 16:2 (Pym 95, 12401). -/
def v1_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Epsilon, .Iota, .Nu]
  ]
theorem v1_328_pair : verseCount .Greek v1_328 = 95 ∧ verseTotal .Greek v1_328 = 12401 := ⟨rfl, rfl⟩

/-- Luke 16:3 (Pym 108, 12920). -/
def v1_329 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omega],
    [.Epsilon, .Pi, .Alpha, .Iota, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_329_pair : verseCount .Greek v1_329 = 108 ∧ verseTotal .Greek v1_329 = 12920 := ⟨rfl, rfl⟩

/-- Luke 16:4 (Pym 73, 10384). -/
def v1_330 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Theta, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_330_pair : verseCount .Greek v1_330 = 73 ∧ verseTotal .Greek v1_330 = 10384 := ⟨rfl, rfl⟩

/-- Luke 16:5 (Pym 94, 15894). -/
def v1_331 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Chi, .Rho, .Epsilon, .Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omega, .Tau, .Omega],
    [.Pi, .Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_331_pair : verseCount .Greek v1_331 = 94 ∧ verseTotal .Greek v1_331 = 15894 := ⟨rfl, rfl⟩

/-- Luke 16:6 (Pym 88, 9617). -/
def v1_332 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon, .Xi, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_332_pair : verseCount .Greek v1_332 = 88 ∧ verseTotal .Greek v1_332 = 9617 := ⟨rfl, rfl⟩

/-- Luke 16:7 (Pym 104, 10827). -/
def v1_333 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Iota, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon, .Xi, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Omicron, .Gamma, .Delta, .Omicron, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_333_pair : verseCount .Greek v1_333 = 104 ∧ verseTotal .Greek v1_333 = 10827 := ⟨rfl, rfl⟩

/-- Luke 16:8 (Pym 142, 20103). -/
def v1_334 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Nu, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_334_pair : verseCount .Greek v1_334 = 142 ∧ verseTotal .Greek v1_334 = 20103 := ⟨rfl, rfl⟩

/-- Luke 16:9 (Pym 101, 12770). -/
def v1_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Iota, .Pi, .Eta],
    [.Delta, .Epsilon, .Xi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v1_335_pair : verseCount .Greek v1_335 = 101 ∧ verseTotal .Greek v1_335 = 12770 := ⟨rfl, rfl⟩

/-- Luke 16:10 (Pym 79, 9825). -/
def v1_336 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_336_pair : verseCount .Greek v1_336 = 79 ∧ verseTotal .Greek v1_336 = 9825 := ⟨rfl, rfl⟩

/-- Luke 16:11 (Pym 63, 7717). -/
def v1_337 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega],
    [.Mu, .Alpha, .Mu, .Omega, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_337_pair : verseCount .Greek v1_337 = 63 ∧ verseTotal .Greek v1_337 = 7717 := ⟨rfl, rfl⟩

/-- Luke 16:12 (Pym 56, 7353). -/
def v1_338 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_338_pair : verseCount .Greek v1_338 = 56 ∧ verseTotal .Greek v1_338 = 7353 := ⟨rfl, rfl⟩

/-- Luke 16:13 (Pym 145, 14426). -/
def v1_339 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Mu, .Omega, .Nu, .Alpha]
  ]
theorem v1_339_pair : verseCount .Greek v1_339 = 145 ∧ verseTotal .Greek v1_339 = 14426 := ⟨rfl, rfl⟩

/-- Luke 16:14 (Pym 70, 8000). -/
def v1_340 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Phi, .Iota, .Lambda, .Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Mu, .Upsilon, .Kappa, .Tau, .Eta, .Rho, .Iota, .Zeta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_340_pair : verseCount .Greek v1_340 = 70 ∧ verseTotal .Greek v1_340 = 8000 := ⟨rfl, rfl⟩

/-- Luke 16:15 (Pym 134, 18733). -/
def v1_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_341_pair : verseCount .Greek v1_341 = 134 ∧ verseTotal .Greek v1_341 = 18733 := ⟨rfl, rfl⟩

/-- Luke 16:16 (Pym 89, 8565). -/
def v1_342 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Beta, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_342_pair : verseCount .Greek v1_342 = 89 ∧ verseTotal .Greek v1_342 = 8565 := ⟨rfl, rfl⟩

/-- Luke 16:17 (Pym 72, 6421). -/
def v1_343 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_343_pair : verseCount .Greek v1_343 = 72 ∧ verseTotal .Greek v1_343 = 6421 := ⟨rfl, rfl⟩

/-- Luke 16:18 (Pym 86, 9802). -/
def v1_344 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Omega, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omega, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Epsilon, .Iota]
  ]
theorem v1_344_pair : verseCount .Greek v1_344 = 86 ∧ verseTotal .Greek v1_344 = 9802 := ⟨rfl, rfl⟩

/-- Luke 16:19 (Pym 84, 9291). -/
def v1_345 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Iota, .Delta, .Upsilon, .Sigma, .Kappa, .Epsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omega, .SigmaFinal]
  ]
theorem v1_345_pair : verseCount .Greek v1_345 = 84 ∧ verseTotal .Greek v1_345 = 9291 := ⟨rfl, rfl⟩

/-- Luke 16:20 (Pym 61, 8573). -/
def v1_346 : VerseOf .Greek := [
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Lambda, .Kappa, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_346_pair : verseCount .Greek v1_346 = 61 ∧ verseTotal .Greek v1_346 = 8573 := ⟨rfl, rfl⟩

/-- Luke 16:21 (Pym 105, 13393). -/
def v1_347 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Pi, .Tau, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Lambda, .Kappa, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_347_pair : verseCount .Greek v1_347 = 105 ∧ verseTotal .Greek v1_347 = 13393 := ⟨rfl, rfl⟩

/-- Luke 16:22 (Pym 107, 10622). -/
def v1_348 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Nu, .Epsilon, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omicron, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Alpha, .Phi, .Eta]
  ]
theorem v1_348_pair : verseCount .Greek v1_348 = 107 ∧ verseTotal .Greek v1_348 = 10622 := ⟨rfl, rfl⟩

/-- Luke 16:23 (Pym 99, 11005). -/
def v1_349 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Eta],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_349_pair : verseCount .Greek v1_349 = 99 ∧ verseTotal .Greek v1_349 = 11005 := ⟨rfl, rfl⟩

/-- Luke 16:24 (Pym 141, 18127). -/
def v1_350 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Alpha, .Psi, .Eta],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Psi, .Upsilon, .Xi, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Delta, .Upsilon, .Nu, .Omega, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Lambda, .Omicron, .Gamma, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v1_350_pair : verseCount .Greek v1_350 = 141 ∧ verseTotal .Greek v1_350 = 18127 := ⟨rfl, rfl⟩

/-- Luke 16:25 (Pym 112, 10157). -/
def v1_351 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Zeta, .Omega, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota]
  ]
theorem v1_351_pair : verseCount .Greek v1_351 = 112 ∧ verseTotal .Greek v1_351 = 10157 := ⟨rfl, rfl⟩

/-- Luke 16:26 (Pym 126, 13575). -/
def v1_352 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Sigma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Kappa, .Tau, .Alpha, .Iota],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Pi, .Epsilon, .Rho, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_352_pair : verseCount .Greek v1_352 = 126 ∧ verseTotal .Greek v1_352 = 13575 := ⟨rfl, rfl⟩

/-- Luke 16:27 (Pym 59, 8176). -/
def v1_353 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Sigma, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Mu, .Psi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_353_pair : verseCount .Greek v1_353 = 59 ∧ verseTotal .Greek v1_353 = 8176 := ⟨rfl, rfl⟩

/-- Luke 16:28 (Pym 89, 12217). -/
def v1_354 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_354_pair : verseCount .Greek v1_354 = 89 ∧ verseTotal .Greek v1_354 = 12217 := ⟨rfl, rfl⟩

/-- Luke 16:29 (Pym 56, 8792). -/
def v1_355 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_355_pair : verseCount .Greek v1_355 = 56 ∧ verseTotal .Greek v1_355 = 8792 := ⟨rfl, rfl⟩

/-- Luke 16:30 (Pym 71, 7640). -/
def v1_356 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_356_pair : verseCount .Greek v1_356 = 71 ∧ verseTotal .Greek v1_356 = 7640 := ⟨rfl, rfl⟩

/-- Luke 16:31 (Pym 81, 12513). -/
def v1_357 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta],
    [.Pi, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_357_pair : verseCount .Greek v1_357 = 81 ∧ verseTotal .Greek v1_357 = 12513 := ⟨rfl, rfl⟩

/-- Luke 17:1 (Pym 82, 8118). -/
def v1_358 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_358_pair : verseCount .Greek v1_358 = 82 ∧ verseTotal .Greek v1_358 = 8118 := ⟨rfl, rfl⟩

/-- Luke 17:2 (Pym 114, 13522). -/
def v1_359 : VerseOf .Greek := [
    [.Lambda, .Upsilon, .Sigma, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Mu, .Upsilon, .Lambda, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Iota, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Eta],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Eta],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Alpha]
  ]
theorem v1_359_pair : verseCount .Greek v1_359 = 114 ∧ verseTotal .Greek v1_359 = 13522 := ⟨rfl, rfl⟩

/-- Luke 17:3 (Pym 73, 9657). -/
def v1_360 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Eta, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Eta],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_360_pair : verseCount .Greek v1_360 = 73 ∧ verseTotal .Greek v1_360 = 9657 := ⟨rfl, rfl⟩

/-- Luke 17:4 (Pym 83, 9932). -/
def v1_361 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Omega],
    [.Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_361_pair : verseCount .Greek v1_361 = 83 ∧ verseTotal .Greek v1_361 = 9932 := ⟨rfl, rfl⟩

/-- Luke 17:5 (Pym 43, 4940). -/
def v1_362 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_362_pair : verseCount .Greek v1_362 = 43 ∧ verseTotal .Greek v1_362 = 4940 := ⟨rfl, rfl⟩

/-- Luke 17:6 (Pym 118, 14306). -/
def v1_363 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omicron, .Nu],
    [.Sigma, .Iota, .Nu, .Alpha, .Pi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Kappa, .Alpha, .Mu, .Iota, .Nu, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Kappa, .Rho, .Iota, .Zeta, .Omega, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_363_pair : verseCount .Greek v1_363 = 118 ∧ verseTotal .Greek v1_363 = 14306 := ⟨rfl, rfl⟩

/-- Luke 17:7 (Pym 94, 13160). -/
def v1_364 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Rho, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu, .Tau, .Alpha],
    [.Eta],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Epsilon]
  ]
theorem v1_364_pair : verseCount .Greek v1_364 = 94 ∧ verseTotal .Greek v1_364 = 13160 := ⟨rfl, rfl⟩

/-- Luke 17:8 (Pym 104, 13130). -/
def v1_365 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Sigma, .Upsilon]
  ]
theorem v1_365_pair : verseCount .Greek v1_365 = 104 ∧ verseTotal .Greek v1_365 = 13130 := ⟨rfl, rfl⟩

/-- Luke 17:9 (Pym 42, 6223). -/
def v1_366 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Alpha]
  ]
theorem v1_366_pair : verseCount .Greek v1_366 = 42 ∧ verseTotal .Greek v1_366 = 6223 := ⟨rfl, rfl⟩

/-- Luke 17:10 (Pym 102, 10808). -/
def v1_367 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Chi, .Rho, .Epsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v1_367_pair : verseCount .Greek v1_367 = 102 ∧ verseTotal .Greek v1_367 = 10808 := ⟨rfl, rfl⟩

/-- Luke 17:11 (Pym 82, 6937). -/
def v1_368 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_368_pair : verseCount .Greek v1_368 = 82 ∧ verseTotal .Greek v1_368 = 6937 := ⟨rfl, rfl⟩

/-- Luke 17:12 (Pym 74, 7692). -/
def v1_369 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Alpha, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Rho, .Omega, .Theta, .Epsilon, .Nu]
  ]
theorem v1_369_pair : verseCount .Greek v1_369 = 74 ∧ verseTotal .Greek v1_369 = 7692 := ⟨rfl, rfl⟩

/-- Luke 17:13 (Pym 49, 5244). -/
def v1_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_370_pair : verseCount .Greek v1_370 = 49 ∧ verseTotal .Greek v1_370 = 5244 := ⟨rfl, rfl⟩

/-- Luke 17:14 (Pym 98, 10624). -/
def v1_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_371_pair : verseCount .Greek v1_371 = 98 ∧ verseTotal .Greek v1_371 = 10624 := ⟨rfl, rfl⟩

/-- Luke 17:15 (Pym 63, 8694). -/
def v1_372 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Alpha, .Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_372_pair : verseCount .Greek v1_372 = 63 ∧ verseTotal .Greek v1_372 = 8694 := ⟨rfl, rfl⟩

/-- Luke 17:16 (Pym 71, 10486). -/
def v1_373 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_373_pair : verseCount .Greek v1_373 = 71 ∧ verseTotal .Greek v1_373 = 10486 := ⟨rfl, rfl⟩

/-- Luke 17:17 (Pym 59, 4176). -/
def v1_374 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Nu, .Epsilon, .Alpha],
    [.Pi, .Omicron, .Upsilon]
  ]
theorem v1_374_pair : verseCount .Greek v1_374 = 59 ∧ verseTotal .Greek v1_374 = 4176 := ⟨rfl, rfl⟩

/-- Luke 17:18 (Pym 60, 8463). -/
def v1_375 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_375_pair : verseCount .Greek v1_375 = 60 ∧ verseTotal .Greek v1_375 = 8463 := ⟨rfl, rfl⟩

/-- Luke 17:19 (Pym 45, 6523). -/
def v1_376 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v1_376_pair : verseCount .Greek v1_376 = 45 ∧ verseTotal .Greek v1_376 = 6523 := ⟨rfl, rfl⟩

/-- Luke 17:20 (Pym 119, 14476). -/
def v1_377 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Eta, .Rho, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_377_pair : verseCount .Greek v1_377 = 119 ∧ verseTotal .Greek v1_377 = 14476 := ⟨rfl, rfl⟩

/-- Luke 17:21 (Pym 60, 7244). -/
def v1_378 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_378_pair : verseCount .Greek v1_378 = 60 ∧ verseTotal .Greek v1_378 = 7244 := ⟨rfl, rfl⟩

/-- Luke 17:22 (Pym 100, 12583). -/
def v1_379 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_379_pair : verseCount .Greek v1_379 = 100 ∧ verseTotal .Greek v1_379 = 12583 := ⟨rfl, rfl⟩

/-- Luke 17:23 (Pym 50, 4913). -/
def v1_380 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Iota, .Omega, .Xi, .Eta, .Tau, .Epsilon]
  ]
theorem v1_380_pair : verseCount .Greek v1_380 = 50 ∧ verseTotal .Greek v1_380 = 4913 := ⟨rfl, rfl⟩

/-- Luke 17:24 (Pym 106, 14848). -/
def v1_381 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Tau, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_381_pair : verseCount .Greek v1_381 = 106 ∧ verseTotal .Greek v1_381 = 14848 := ⟨rfl, rfl⟩

/-- Luke 17:25 (Pym 63, 5352). -/
def v1_382 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_382_pair : verseCount .Greek v1_382 = 63 ∧ verseTotal .Greek v1_382 = 5352 := ⟨rfl, rfl⟩

/-- Luke 17:26 (Pym 75, 10461). -/
def v1_383 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Omega, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_383_pair : verseCount .Greek v1_383 = 75 ∧ verseTotal .Greek v1_383 = 10461 := ⟨rfl, rfl⟩

/-- Luke 17:27 (Pym 102, 9326). -/
def v1_384 : VerseOf .Greek := [
    [.Eta, .Sigma, .Theta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Nu, .Omega, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Upsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_384_pair : verseCount .Greek v1_384 = 102 ∧ verseTotal .Greek v1_384 = 9326 := ⟨rfl, rfl⟩

/-- Luke 17:28 (Pym 78, 10328). -/
def v1_385 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Omega, .Tau],
    [.Eta, .Sigma, .Theta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Nu, .Omicron, .Nu],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_385_pair : verseCount .Greek v1_385 = 78 ∧ verseTotal .Greek v1_385 = 10328 := ⟨rfl, rfl⟩

/-- Luke 17:29 (Pym 72, 6841). -/
def v1_386 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Omega, .Tau],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Epsilon, .Beta, .Rho, .Epsilon, .Xi, .Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_386_pair : verseCount .Greek v1_386 = 72 ∧ verseTotal .Greek v1_386 = 6841 := ⟨rfl, rfl⟩

/-- Luke 17:30 (Pym 50, 6331). -/
def v1_387 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_387_pair : verseCount .Greek v1_387 = 50 ∧ verseTotal .Greek v1_387 = 6331 := ⟨rfl, rfl⟩

/-- Luke 17:31 (Pym 116, 15053). -/
def v1_388 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Tau, .Omega],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega]
  ]
theorem v1_388_pair : verseCount .Greek v1_388 = 116 ∧ verseTotal .Greek v1_388 = 15053 := ⟨rfl, rfl⟩

/-- Luke 17:32 (Pym 25, 3365). -/
def v1_389 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Lambda, .Omega, .Tau]
  ]
theorem v1_389_pair : verseCount .Greek v1_389 = 25 ∧ verseTotal .Greek v1_389 = 3365 := ⟨rfl, rfl⟩

/-- Luke 17:33 (Pym 78, 8789). -/
def v1_390 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Zeta, .Omega, .Omicron, .Gamma, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_390_pair : verseCount .Greek v1_390 = 78 ∧ verseTotal .Greek v1_390 = 8789 := ⟨rfl, rfl⟩

/-- Luke 17:34 (Pym 82, 8607). -/
def v1_391 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_391_pair : verseCount .Greek v1_391 = 82 ∧ verseTotal .Greek v1_391 = 8607 := ⟨rfl, rfl⟩

/-- Luke 17:35 (Pym 65, 5894). -/
def v1_392 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Eta],
    [.Mu, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_392_pair : verseCount .Greek v1_392 = 65 ∧ verseTotal .Greek v1_392 = 5894 := ⟨rfl, rfl⟩

/-- Luke 17:37 (Pym 89, 10007). -/
def v1_393 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Epsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_393_pair : verseCount .Greek v1_393 = 89 ∧ verseTotal .Greek v1_393 = 10007 := ⟨rfl, rfl⟩

/-- Luke 18:1 (Pym 71, 6369). -/
def v1_394 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v1_394_pair : verseCount .Greek v1_394 = 71 ∧ verseTotal .Greek v1_394 = 6369 := ⟨rfl, rfl⟩

/-- Luke 18:2 (Pym 71, 6937). -/
def v1_395 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Nu, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_395_pair : verseCount .Greek v1_395 = 71 ∧ verseTotal .Greek v1_395 = 6937 := ⟨rfl, rfl⟩

/-- Luke 18:3 (Pym 77, 7254). -/
def v1_396 : VerseOf .Greek := [
    [.Chi, .Eta, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Delta, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_396_pair : verseCount .Greek v1_396 = 77 ∧ verseTotal .Greek v1_396 = 7254 := ⟨rfl, rfl⟩

/-- Luke 18:4 (Pym 88, 9194). -/
def v1_397 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_397_pair : verseCount .Greek v1_397 = 88 ∧ verseTotal .Greek v1_397 = 9194 := ⟨rfl, rfl⟩

/-- Luke 18:5 (Pym 81, 8894). -/
def v1_398 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Gamma, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omega, .Pi, .Iota, .Alpha, .Zeta, .Eta],
    [.Mu, .Epsilon]
  ]
theorem v1_398_pair : verseCount .Greek v1_398 = 81 ∧ verseTotal .Greek v1_398 = 8894 := ⟨rfl, rfl⟩

/-- Luke 18:6 (Pym 46, 3851). -/
def v1_399 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_399_pair : verseCount .Greek v1_399 = 46 ∧ verseTotal .Greek v1_399 = 3851 := ⟨rfl, rfl⟩
