/-!
# The Tapestry — NT 09-Ga, part 1 of 1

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


/-- Galatians 1:1 (Pym 100, 13362). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 100 ∧ verseTotal .Greek v0_0 = 13362 := ⟨rfl, rfl⟩

/-- Galatians 1:2 (Pym 50, 4211). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 50 ∧ verseTotal .Greek v0_1 = 4211 := ⟨rfl, rfl⟩

/-- Galatians 1:3 (Pym 56, 7306). -/
def v0_2 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 56 ∧ verseTotal .Greek v0_2 = 7306 := ⟨rfl, rfl⟩

/-- Galatians 1:4 (Pym 112, 17166). -/
def v0_3 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 112 ∧ verseTotal .Greek v0_3 = 17166 := ⟨rfl, rfl⟩

/-- Galatians 1:5 (Pym 32, 6150). -/
def v0_4 : VerseOf .Greek := [
    [.Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 32 ∧ verseTotal .Greek v0_4 = 6150 := ⟨rfl, rfl⟩

/-- Galatians 1:6 (Pym 86, 12715). -/
def v0_5 : VerseOf .Greek := [
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 86 ∧ verseTotal .Greek v0_5 = 12715 := ⟨rfl, rfl⟩

/-- Galatians 1:7 (Pym 88, 10066). -/
def v0_6 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 88 ∧ verseTotal .Greek v0_6 = 10066 := ⟨rfl, rfl⟩

/-- Galatians 1:8 (Pym 82, 6054). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Omega]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 82 ∧ verseTotal .Greek v0_7 = 6054 := ⟨rfl, rfl⟩

/-- Galatians 1:9 (Pym 77, 7078). -/
def v0_8 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Omega]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 77 ∧ verseTotal .Greek v0_8 = 7078 := ⟨rfl, rfl⟩

/-- Galatians 1:10 (Pym 94, 11729). -/
def v0_9 : VerseOf .Greek := [
    [.Alpha, .Rho, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Theta, .Omega],
    [.Eta],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta],
    [.Zeta, .Eta, .Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Rho, .Epsilon, .Sigma, .Kappa, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Eta, .Mu, .Eta, .Nu]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 94 ∧ verseTotal .Greek v0_9 = 11729 := ⟨rfl, rfl⟩

/-- Galatians 1:11 (Pym 76, 8944). -/
def v0_10 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 76 ∧ verseTotal .Greek v0_10 = 8944 := ⟨rfl, rfl⟩

/-- Galatians 1:12 (Pym 77, 10410). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Chi, .Theta, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 77 ∧ verseTotal .Greek v0_11 = 10410 := ⟨rfl, rfl⟩

/-- Galatians 1:13 (Pym 102, 11638). -/
def v0_12 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Sigma, .Mu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Theta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 102 ∧ verseTotal .Greek v0_12 = 11638 := ⟨rfl, rfl⟩

/-- Galatians 1:14 (Pym 111, 18584). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Sigma, .Mu, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Iota, .Kappa, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Kappa, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Epsilon, .Omega, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 111 ∧ verseTotal .Greek v0_13 = 18584 := ⟨rfl, rfl⟩

/-- Galatians 1:15 (Pym 71, 7400). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Kappa],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 71 ∧ verseTotal .Greek v0_14 = 7400 := ⟨rfl, rfl⟩

/-- Galatians 1:16 (Pym 96, 10006). -/
def v0_15 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omega, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Mu, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 96 ∧ verseTotal .Greek v0_15 = 10006 := ⟨rfl, rfl⟩

/-- Galatians 1:17 (Pym 98, 8728). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Nu, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha, .Beta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 98 ∧ verseTotal .Greek v0_16 = 8728 := ⟨rfl, rfl⟩

/-- Galatians 1:18 (Pym 86, 6630). -/
def v0_17 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Alpha, .Nu, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Iota, .Sigma, .Tau, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Eta, .Phi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 86 ∧ verseTotal .Greek v0_17 = 6630 := ⟨rfl, rfl⟩

/-- Galatians 1:19 (Pym 58, 7785). -/
def v0_18 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 58 ∧ verseTotal .Greek v0_18 = 7785 := ⟨rfl, rfl⟩

/-- Galatians 1:20 (Pym 43, 6797). -/
def v0_19 : VerseOf .Greek := [
    [.Alpha],
    [.Delta, .Epsilon],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 43 ∧ verseTotal .Greek v0_19 = 6797 := ⟨rfl, rfl⟩

/-- Galatians 1:21 (Pym 46, 3745). -/
def v0_20 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Lambda, .Iota, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 46 ∧ verseTotal .Greek v0_20 = 3745 := ⟨rfl, rfl⟩

/-- Galatians 1:22 (Pym 63, 9099). -/
def v0_21 : VerseOf .Greek := [
    [.Eta, .Mu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 63 ∧ verseTotal .Greek v0_21 = 9099 := ⟨rfl, rfl⟩

/-- Galatians 1:23 (Pym 76, 7582). -/
def v0_22 : VerseOf .Greek := [
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Rho, .Theta, .Epsilon, .Iota]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 76 ∧ verseTotal .Greek v0_22 = 7582 := ⟨rfl, rfl⟩

/-- Galatians 1:24 (Pym 24, 1032). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 24 ∧ verseTotal .Greek v0_23 = 1032 := ⟨rfl, rfl⟩

/-- Galatians 2:1 (Pym 80, 7654). -/
def v0_24 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Tau, .Omicron, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 80 ∧ verseTotal .Greek v0_24 = 7654 := ⟨rfl, rfl⟩

/-- Galatians 2:2 (Pym 120, 12128). -/
def v0_25 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Mu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Rho, .Epsilon, .Chi, .Omega],
    [.Eta],
    [.Epsilon, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 120 ∧ verseTotal .Greek v0_25 = 12128 := ⟨rfl, rfl⟩

/-- Galatians 2:3 (Pym 48, 4159). -/
def v0_26 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu],
    [.Omega, .Nu],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Theta, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Mu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 48 ∧ verseTotal .Greek v0_26 = 4159 := ⟨rfl, rfl⟩

/-- Galatians 2:4 (Pym 123, 15137). -/
def v0_27 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Alpha, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 123 ∧ verseTotal .Greek v0_27 = 15137 := ⟨rfl, rfl⟩

/-- Galatians 2:5 (Pym 71, 6550). -/
def v0_28 : VerseOf .Greek := [
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .Xi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 71 ∧ verseTotal .Greek v0_28 = 6550 := ⟨rfl, rfl⟩

/-- Galatians 2:6 (Pym 119, 12518). -/
def v0_29 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Omicron, .Pi, .Omicron, .Iota, .Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 119 ∧ verseTotal .Greek v0_29 = 12518 := ⟨rfl, rfl⟩

/-- Galatians 2:7 (Pym 84, 9378). -/
def v0_30 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 84 ∧ verseTotal .Greek v0_30 = 9378 := ⟨rfl, rfl⟩

/-- Galatians 2:8 (Pym 67, 5549). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Eta, .Rho, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 67 ∧ verseTotal .Greek v0_31 = 5549 := ⟨rfl, rfl⟩

/-- Galatians 2:9 (Pym 153, 13575). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 153 ∧ verseTotal .Greek v0_32 = 13575 := ⟨rfl, rfl⟩

/-- Galatians 2:10 (Pym 58, 9031). -/
def v0_33 : VerseOf .Greek := [
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Tau, .Omega, .Chi, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 58 ∧ verseTotal .Greek v0_33 = 9031 := ⟨rfl, rfl⟩

/-- Galatians 2:11 (Pym 70, 8896). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 70 ∧ verseTotal .Greek v0_34 = 8896 := ⟨rfl, rfl⟩

/-- Galatians 2:12 (Pym 113, 13791). -/
def v0_35 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Sigma, .Theta, .Iota, .Epsilon, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 113 ∧ verseTotal .Greek v0_35 = 13791 := ⟨rfl, rfl⟩

/-- Galatians 2:13 (Pym 80, 9824). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Upsilon, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Eta, .Chi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 80 ∧ verseTotal .Greek v0_36 = 9824 := ⟨rfl, rfl⟩

/-- Galatians 2:14 (Pym 156, 17955). -/
def v0_37 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Rho, .Theta, .Omicron, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Eta, .Phi, .Alpha],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Zeta, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 156 ∧ verseTotal .Greek v0_37 = 17955 := ⟨rfl, rfl⟩

/-- Galatians 2:15 (Pym 40, 4805). -/
def v0_38 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 40 ∧ verseTotal .Greek v0_38 = 4805 := ⟨rfl, rfl⟩

/-- Galatians 2:16 (Pym 193, 25005). -/
def v0_39 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 193 ∧ verseTotal .Greek v0_39 = 25005 := ⟨rfl, rfl⟩

/-- Galatians 2:17 (Pym 93, 10354). -/
def v0_40 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 93 ∧ verseTotal .Greek v0_40 = 10354 := ⟨rfl, rfl⟩

/-- Galatians 2:18 (Pym 57, 6754). -/
def v0_41 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omega]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 57 ∧ verseTotal .Greek v0_41 = 6754 := ⟨rfl, rfl⟩

/-- Galatians 2:19 (Pym 55, 9190). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Zeta, .Eta, .Sigma, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 55 ∧ verseTotal .Greek v0_42 = 9190 := ⟨rfl, rfl⟩

/-- Galatians 2:20 (Pym 114, 15126). -/
def v0_43 : VerseOf .Greek := [
    [.Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Zeta, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Zeta, .Omega],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Zeta, .Omega],
    [.Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 114 ∧ verseTotal .Greek v0_43 = 15126 := ⟨rfl, rfl⟩

/-- Galatians 2:21 (Pym 70, 8258). -/
def v0_44 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Rho, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 70 ∧ verseTotal .Greek v0_44 = 8258 := ⟨rfl, rfl⟩

/-- Galatians 3:1 (Pym 80, 10467). -/
def v0_45 : VerseOf .Greek := [
    [.Omega],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Kappa, .Alpha, .Nu, .Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 80 ∧ verseTotal .Greek v0_45 = 10467 := ⟨rfl, rfl⟩

/-- Galatians 3:2 (Pym 68, 9084). -/
def v0_46 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Mu, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 68 ∧ verseTotal .Greek v0_46 = 9084 := ⟨rfl, rfl⟩

/-- Galatians 3:3 (Pym 54, 5557). -/
def v0_47 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 54 ∧ verseTotal .Greek v0_47 = 5557 := ⟨rfl, rfl⟩

/-- Galatians 3:4 (Pym 29, 1817). -/
def v0_48 : VerseOf .Greek := [
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Kappa, .Eta],
    [.Epsilon, .Iota],
    [.Gamma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Kappa, .Eta]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 29 ∧ verseTotal .Greek v0_48 = 1817 := ⟨rfl, rfl⟩

/-- Galatians 3:5 (Pym 77, 9691). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 77 ∧ verseTotal .Greek v0_49 = 9691 := ⟨rfl, rfl⟩

/-- Galatians 3:6 (Pym 55, 7249). -/
def v0_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 55 ∧ verseTotal .Greek v0_50 = 7249 := ⟨rfl, rfl⟩

/-- Galatians 3:7 (Pym 46, 5335). -/
def v0_51 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 46 ∧ verseTotal .Greek v0_51 = 5335 := ⟨rfl, rfl⟩

/-- Galatians 3:8 (Pym 105, 9685). -/
def v0_52 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 105 ∧ verseTotal .Greek v0_52 = 9685 := ⟨rfl, rfl⟩

/-- Galatians 3:9 (Pym 42, 7629). -/
def v0_53 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 42 ∧ verseTotal .Greek v0_53 = 7629 := ⟨rfl, rfl⟩

/-- Galatians 3:10 (Pym 134, 13659). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 134 ∧ verseTotal .Greek v0_54 = 13659 := ⟨rfl, rfl⟩

/-- Galatians 3:11 (Pym 68, 8093). -/
def v0_55 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 68 ∧ verseTotal .Greek v0_55 = 8093 := ⟨rfl, rfl⟩

/-- Galatians 3:12 (Pym 55, 6153). -/
def v0_56 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 55 ∧ verseTotal .Greek v0_56 = 6153 := ⟨rfl, rfl⟩

/-- Galatians 3:13 (Pym 110, 11094). -/
def v0_57 : VerseOf .Greek := [
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 110 ∧ verseTotal .Greek v0_57 = 11094 := ⟨rfl, rfl⟩

/-- Galatians 3:14 (Pym 97, 10790). -/
def v0_58 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Eta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 97 ∧ verseTotal .Greek v0_58 = 10790 := ⟨rfl, rfl⟩

/-- Galatians 3:15 (Pym 81, 9322). -/
def v0_59 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Mu, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Theta, .Epsilon, .Tau, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Delta, .Iota, .Alpha, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 81 ∧ verseTotal .Greek v0_59 = 9322 := ⟨rfl, rfl⟩

/-- Galatians 3:16 (Pym 124, 15647). -/
def v0_60 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 124 ∧ verseTotal .Greek v0_60 = 15647 := ⟨rfl, rfl⟩

/-- Galatians 3:17 (Pym 122, 12695). -/
def v0_61 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Kappa, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Upsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 122 ∧ verseTotal .Greek v0_61 = 12695 := ⟨rfl, rfl⟩

/-- Galatians 3:18 (Pym 78, 5596). -/
def v0_62 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 78 ∧ verseTotal .Greek v0_62 = 5596 := ⟨rfl, rfl⟩

/-- Galatians 3:19 (Pym 100, 11977). -/
def v0_63 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Sigma, .Epsilon, .Omega, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Epsilon, .Theta, .Eta],
    [.Alpha, .Chi, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Omega],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 100 ∧ verseTotal .Greek v0_63 = 11977 := ⟨rfl, rfl⟩

/-- Galatians 3:20 (Pym 37, 3365). -/
def v0_64 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Sigma, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 37 ∧ verseTotal .Greek v0_64 = 3365 := ⟨rfl, rfl⟩

/-- Galatians 3:21 (Pym 104, 11045). -/
def v0_65 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Eta, .Nu],
    [.Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 104 ∧ verseTotal .Greek v0_65 = 11045 := ⟨rfl, rfl⟩

/-- Galatians 3:22 (Pym 92, 10034). -/
def v0_66 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 92 ∧ verseTotal .Greek v0_66 = 10034 := ⟨rfl, rfl⟩

/-- Galatians 3:23 (Pym 90, 8818). -/
def v0_67 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Phi, .Rho, .Omicron, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Lambda, .Epsilon, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 90 ∧ verseTotal .Greek v0_67 = 8818 := ⟨rfl, rfl⟩

/-- Galatians 3:24 (Pym 64, 9036). -/
def v0_68 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 64 ∧ verseTotal .Greek v0_68 = 9036 := ⟨rfl, rfl⟩

/-- Galatians 3:25 (Pym 44, 5711). -/
def v0_69 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 44 ∧ verseTotal .Greek v0_69 = 5711 := ⟨rfl, rfl⟩

/-- Galatians 3:26 (Pym 47, 7095). -/
def v0_70 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 47 ∧ verseTotal .Greek v0_70 = 7095 := ⟨rfl, rfl⟩

/-- Galatians 3:27 (Pym 45, 5128). -/
def v0_71 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 45 ∧ verseTotal .Greek v0_71 = 5128 := ⟨rfl, rfl⟩

/-- Galatians 3:28 (Pym 100, 10816). -/
def v0_72 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Eta, .Lambda, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 100 ∧ verseTotal .Greek v0_72 = 10816 := ⟨rfl, rfl⟩

/-- Galatians 3:29 (Pym 61, 5289). -/
def v0_73 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 61 ∧ verseTotal .Greek v0_73 = 5289 := ⟨rfl, rfl⟩

/-- Galatians 4:1 (Pym 73, 9462). -/
def v0_74 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 73 ∧ verseTotal .Greek v0_74 = 9462 := ⟨rfl, rfl⟩

/-- Galatians 4:2 (Pym 60, 6928). -/
def v0_75 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 60 ∧ verseTotal .Greek v0_75 = 6928 := ⟨rfl, rfl⟩

/-- Galatians 4:3 (Pym 65, 7938). -/
def v0_76 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 65 ∧ verseTotal .Greek v0_76 = 7938 := ⟨rfl, rfl⟩

/-- Galatians 4:4 (Pym 93, 9496). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 93 ∧ verseTotal .Greek v0_77 = 9496 := ⟨rfl, rfl⟩

/-- Galatians 4:5 (Pym 49, 4562). -/
def v0_78 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Iota, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 49 ∧ verseTotal .Greek v0_78 = 4562 := ⟨rfl, rfl⟩

/-- Galatians 4:6 (Pym 83, 9024). -/
def v0_79 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Alpha, .Beta, .Beta, .Alpha],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 83 ∧ verseTotal .Greek v0_79 = 9024 := ⟨rfl, rfl⟩

/-- Galatians 4:7 (Pym 54, 5533). -/
def v0_80 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 54 ∧ verseTotal .Greek v0_80 = 5533 := ⟨rfl, rfl⟩

/-- Galatians 4:8 (Pym 56, 6187). -/
def v0_81 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Iota],
    [.Theta, .Epsilon, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 56 ∧ verseTotal .Greek v0_81 = 6187 := ⟨rfl, rfl⟩

/-- Galatians 4:9 (Pym 116, 13339). -/
def v0_82 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Alpha],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 116 ∧ verseTotal .Greek v0_82 = 13339 := ⟨rfl, rfl⟩

/-- Galatians 4:10 (Pym 48, 3802). -/
def v0_83 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Eta, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 48 ∧ verseTotal .Greek v0_83 = 3802 := ⟨rfl, rfl⟩

/-- Galatians 4:11 (Pym 37, 3988). -/
def v0_84 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Eta],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Kappa, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 37 ∧ verseTotal .Greek v0_84 = 3988 := ⟨rfl, rfl⟩

/-- Galatians 4:12 (Pym 59, 8119). -/
def v0_85 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Eta, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 59 ∧ verseTotal .Greek v0_85 = 8119 := ⟨rfl, rfl⟩

/-- Galatians 4:13 (Pym 58, 4631). -/
def v0_86 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 58 ∧ verseTotal .Greek v0_86 = 4631 := ⟨rfl, rfl⟩

/-- Galatians 4:14 (Pym 102, 12049). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Tau, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 102 ∧ verseTotal .Greek v0_87 = 12049 := ⟨rfl, rfl⟩

/-- Galatians 4:15 (Pym 85, 12813). -/
def v0_88 : VerseOf .Greek := [
    [.Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Omicron, .Rho, .Upsilon, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 85 ∧ verseTotal .Greek v0_88 = 12813 := ⟨rfl, rfl⟩

/-- Galatians 4:16 (Pym 32, 5514). -/
def v0_89 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 32 ∧ verseTotal .Greek v0_89 = 5514 := ⟨rfl, rfl⟩

/-- Galatians 4:17 (Pym 60, 6967). -/
def v0_90 : VerseOf .Greek := [
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 60 ∧ verseTotal .Greek v0_90 = 6967 := ⟨rfl, rfl⟩

/-- Galatians 4:18 (Pym 61, 5534). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 61 ∧ verseTotal .Greek v0_91 = 5534 := ⟨rfl, rfl⟩

/-- Galatians 4:19 (Pym 49, 8378). -/
def v0_92 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omega, .Delta, .Iota, .Nu, .Omega],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Rho, .Phi, .Omega, .Theta, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 49 ∧ verseTotal .Greek v0_92 = 8378 := ⟨rfl, rfl⟩

/-- Galatians 4:20 (Pym 67, 6087). -/
def v0_93 : VerseOf .Greek := [
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 67 ∧ verseTotal .Greek v0_93 = 6087 := ⟨rfl, rfl⟩

/-- Galatians 4:21 (Pym 50, 4114). -/
def v0_94 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 50 ∧ verseTotal .Greek v0_94 = 4114 := ⟨rfl, rfl⟩

/-- Galatians 4:22 (Pym 71, 6043). -/
def v0_95 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Delta, .Upsilon, .Omicron],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 71 ∧ verseTotal .Greek v0_95 = 6043 := ⟨rfl, rfl⟩

/-- Galatians 4:23 (Pym 69, 4090). -/
def v0_96 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 69 ∧ verseTotal .Greek v0_96 = 4090 := ⟨rfl, rfl⟩

/-- Galatians 4:24 (Pym 96, 7843). -/
def v0_97 : VerseOf .Greek := [
    [.Alpha, .Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Nu, .Omega, .Sigma, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Rho]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 96 ∧ verseTotal .Greek v0_97 = 7843 := ⟨rfl, rfl⟩

/-- Galatians 4:25 (Pym 86, 10362). -/
def v0_98 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Rho],
    [.Sigma, .Iota, .Nu, .Alpha],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Rho, .Alpha, .Beta, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 86 ∧ verseTotal .Greek v0_98 = 10362 := ⟨rfl, rfl⟩

/-- Galatians 4:26 (Pym 47, 5289). -/
def v0_99 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Omega],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 47 ∧ verseTotal .Greek v0_99 = 5289 := ⟨rfl, rfl⟩

/-- Galatians 4:27 (Pym 114, 12332). -/
def v0_100 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Eta, .Tau, .Iota],
    [.Sigma, .Tau, .Epsilon, .Iota, .Rho, .Alpha],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Tau, .Iota, .Kappa, .Tau, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Rho, .Eta, .Xi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Omicron, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Delta, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 114 ∧ verseTotal .Greek v0_100 = 12332 := ⟨rfl, rfl⟩

/-- Galatians 4:28 (Pym 42, 3062). -/
def v0_101 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 42 ∧ verseTotal .Greek v0_101 = 3062 := ⟨rfl, rfl⟩

/-- Galatians 4:29 (Pym 61, 7438). -/
def v0_102 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Omega, .Kappa, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 61 ∧ verseTotal .Greek v0_102 = 7438 := ⟨rfl, rfl⟩

/-- Galatians 4:30 (Pym 109, 10022). -/
def v0_103 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 109 ∧ verseTotal .Greek v0_103 = 10022 := ⟨rfl, rfl⟩

/-- Galatians 4:31 (Pym 48, 3728). -/
def v0_104 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 48 ∧ verseTotal .Greek v0_104 = 3728 := ⟨rfl, rfl⟩

/-- Galatians 5:1 (Pym 73, 8631). -/
def v0_105 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Zeta, .Upsilon, .Gamma, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 73 ∧ verseTotal .Greek v0_105 = 8631 := ⟨rfl, rfl⟩

/-- Galatians 5:2 (Pym 62, 8402). -/
def v0_106 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 62 ∧ verseTotal .Greek v0_106 = 8402 := ⟨rfl, rfl⟩

/-- Galatians 5:3 (Pym 78, 8450). -/
def v0_107 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 78 ∧ verseTotal .Greek v0_107 = 8450 := ⟨rfl, rfl⟩

/-- Galatians 5:4 (Pym 63, 7432). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 63 ∧ verseTotal .Greek v0_108 = 7432 := ⟨rfl, rfl⟩

/-- Galatians 5:5 (Pym 54, 4816). -/
def v0_109 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 54 ∧ verseTotal .Greek v0_109 = 4816 := ⟨rfl, rfl⟩

/-- Galatians 5:6 (Pym 79, 9564). -/
def v0_110 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Tau, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 79 ∧ verseTotal .Greek v0_110 = 9564 := ⟨rfl, rfl⟩

/-- Galatians 5:7 (Pym 48, 5176). -/
def v0_111 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Rho, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Omicron, .Psi, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 48 ∧ verseTotal .Greek v0_111 = 5176 := ⟨rfl, rfl⟩

/-- Galatians 5:8 (Pym 30, 3538). -/
def v0_112 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .Nu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 30 ∧ verseTotal .Greek v0_112 = 3538 := ⟨rfl, rfl⟩

/-- Galatians 5:9 (Pym 26, 2785). -/
def v0_113 : VerseOf .Greek := [
    [.Mu, .Iota, .Kappa, .Rho, .Alpha],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Upsilon, .Rho, .Alpha, .Mu, .Alpha],
    [.Zeta, .Upsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 26 ∧ verseTotal .Greek v0_113 = 2785 := ⟨rfl, rfl⟩

/-- Galatians 5:10 (Pym 84, 10058). -/
def v0_114 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Eta]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 84 ∧ verseTotal .Greek v0_114 = 10058 := ⟨rfl, rfl⟩

/-- Galatians 5:11 (Pym 80, 9628). -/
def v0_115 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 80 ∧ verseTotal .Greek v0_115 = 9628 := ⟨rfl, rfl⟩

/-- Galatians 5:12 (Pym 39, 4727). -/
def v0_116 : VerseOf .Greek := [
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 39 ∧ verseTotal .Greek v0_116 = 4727 := ⟨rfl, rfl⟩

/-- Galatians 5:13 (Pym 104, 7814). -/
def v0_117 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 104 ∧ verseTotal .Greek v0_117 = 7814 := ⟨rfl, rfl⟩

/-- Galatians 5:14 (Pym 66, 8549). -/
def v0_118 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 66 ∧ verseTotal .Greek v0_118 = 8549 := ⟨rfl, rfl⟩

/-- Galatians 5:15 (Pym 59, 5172). -/
def v0_119 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Alpha, .Kappa, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Upsilon, .Pi],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Lambda, .Omega, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 59 ∧ verseTotal .Greek v0_119 = 5172 := ⟨rfl, rfl⟩

/-- Galatians 5:16 (Pym 55, 5227). -/
def v0_120 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 55 ∧ verseTotal .Greek v0_120 = 5227 := ⟨rfl, rfl⟩

/-- Galatians 5:17 (Pym 107, 9836). -/
def v0_121 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 107 ∧ verseTotal .Greek v0_121 = 9836 := ⟨rfl, rfl⟩

/-- Galatians 5:18 (Pym 33, 2963). -/
def v0_122 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 33 ∧ verseTotal .Greek v0_122 = 2963 := ⟨rfl, rfl⟩

/-- Galatians 5:19 (Pym 62, 4581). -/
def v0_123 : VerseOf .Greek := [
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 62 ∧ verseTotal .Greek v0_123 = 4581 := ⟨rfl, rfl⟩

/-- Galatians 5:20 (Pym 68, 6010). -/
def v0_124 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Iota, .Alpha],
    [.Phi, .Alpha, .Rho, .Mu, .Alpha, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Theta, .Upsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Iota],
    [.Delta, .Iota, .Chi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 68 ∧ verseTotal .Greek v0_124 = 6010 := ⟨rfl, rfl⟩

/-- Galatians 5:21 (Pym 112, 12309). -/
def v0_125 : VerseOf .Greek := [
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Theta, .Alpha, .Iota],
    [.Kappa, .Omega, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha],
    [.Pi, .Rho, .Omicron, .Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 112 ∧ verseTotal .Greek v0_125 = 12309 := ⟨rfl, rfl⟩

/-- Galatians 5:22 (Pym 75, 8756). -/
def v0_126 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Sigma, .Upsilon, .Nu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 75 ∧ verseTotal .Greek v0_126 = 8756 := ⟨rfl, rfl⟩

/-- Galatians 5:23 (Pym 44, 6491). -/
def v0_127 : VerseOf .Greek := [
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 44 ∧ verseTotal .Greek v0_127 = 6491 := ⟨rfl, rfl⟩

/-- Galatians 5:24 (Pym 65, 8212). -/
def v0_128 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 65 ∧ verseTotal .Greek v0_128 = 8212 := ⟨rfl, rfl⟩

/-- Galatians 5:25 (Pym 35, 4795). -/
def v0_129 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 35 ∧ verseTotal .Greek v0_129 = 4795 := ⟨rfl, rfl⟩

/-- Galatians 5:26 (Pym 58, 5073). -/
def v0_130 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Delta, .Omicron, .Xi, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 58 ∧ verseTotal .Greek v0_130 = 5073 := ⟨rfl, rfl⟩

/-- Galatians 6:1 (Pym 135, 15398). -/
def v0_131 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Pi, .Omega, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 135 ∧ verseTotal .Greek v0_131 = 15398 := ⟨rfl, rfl⟩

/-- Galatians 6:2 (Pym 60, 8713). -/
def v0_132 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Rho, .Eta],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 60 ∧ verseTotal .Greek v0_132 = 8713 := ⟨rfl, rfl⟩

/-- Galatians 6:3 (Pym 42, 3945). -/
def v0_133 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Omega, .Nu],
    [.Phi, .Rho, .Epsilon, .Nu, .Alpha, .Pi, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 42 ∧ verseTotal .Greek v0_133 = 3945 := ⟨rfl, rfl⟩

/-- Galatians 6:4 (Pym 84, 9069). -/
def v0_134 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 84 ∧ verseTotal .Greek v0_134 = 9069 := ⟨rfl, rfl⟩

/-- Galatians 6:5 (Pym 32, 3233). -/
def v0_135 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 32 ∧ verseTotal .Greek v0_135 = 3233 := ⟨rfl, rfl⟩

/-- Galatians 6:6 (Pym 59, 8150). -/
def v0_136 : VerseOf .Greek := [
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Epsilon, .Iota, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 59 ∧ verseTotal .Greek v0_136 = 8150 := ⟨rfl, rfl⟩

/-- Galatians 6:7 (Pym 64, 5832). -/
def v0_137 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Upsilon, .Kappa, .Tau, .Eta, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 64 ∧ verseTotal .Greek v0_137 = 5832 := ⟨rfl, rfl⟩

/-- Galatians 6:8 (Pym 105, 12580). -/
def v0_138 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 105 ∧ verseTotal .Greek v0_138 = 12580 := ⟨rfl, rfl⟩

/-- Galatians 6:9 (Pym 62, 5823). -/
def v0_139 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Delta, .Iota, .Omega],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Lambda, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 62 ∧ verseTotal .Greek v0_139 = 5823 := ⟨rfl, rfl⟩

/-- Galatians 6:10 (Pym 83, 10099). -/
def v0_140 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 83 ∧ verseTotal .Greek v0_140 = 10099 := ⟨rfl, rfl⟩

/-- Galatians 6:11 (Pym 42, 3593). -/
def v0_141 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Eta, .Lambda, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 42 ∧ verseTotal .Greek v0_141 = 3593 := ⟨rfl, rfl⟩

/-- Galatians 6:12 (Pym 102, 14318). -/
def v0_142 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 102 ∧ verseTotal .Greek v0_142 = 14318 := ⟨rfl, rfl⟩

/-- Galatians 6:13 (Pym 103, 10908). -/
def v0_143 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 103 ∧ verseTotal .Greek v0_143 = 10908 := ⟨rfl, rfl⟩

/-- Galatians 6:14 (Pym 96, 15267). -/
def v0_144 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 96 ∧ verseTotal .Greek v0_144 = 15267 := ⟨rfl, rfl⟩

/-- Galatians 6:15 (Pym 51, 5137). -/
def v0_145 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 51 ∧ verseTotal .Greek v0_145 = 5137 := ⟨rfl, rfl⟩

/-- Galatians 6:16 (Pym 76, 9797). -/
def v0_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Nu, .Omicron, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 76 ∧ verseTotal .Greek v0_146 = 9797 := ⟨rfl, rfl⟩

/-- Galatians 6:17 (Pym 76, 12401). -/
def v0_147 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omega]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 76 ∧ verseTotal .Greek v0_147 = 12401 := ⟨rfl, rfl⟩

/-- Galatians 6:18 (Pym 62, 10226). -/
def v0_148 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 62 ∧ verseTotal .Greek v0_148 = 10226 := ⟨rfl, rfl⟩
