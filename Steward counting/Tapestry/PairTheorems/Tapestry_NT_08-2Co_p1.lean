/-!
# The Tapestry — NT 08-2Co, part 1 of 1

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


/-- 2 Corinthians 1:1 (Pym 133, 15162). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omega],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 133 ∧ verseTotal .Greek v0_0 = 15162 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:2 (Pym 56, 7306). -/
def v0_1 : VerseOf .Greek := [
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
theorem v0_1_pair : verseCount .Greek v0_1 = 56 ∧ verseTotal .Greek v0_1 = 7306 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:3 (Pym 88, 12354). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 88 ∧ verseTotal .Greek v0_2 = 12354 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:4 (Pym 123, 13160). -/
def v0_3 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 123 ∧ verseTotal .Greek v0_3 = 13160 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:5 (Pym 91, 12917). -/
def v0_4 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 91 ∧ verseTotal .Greek v0_4 = 12917 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:6 (Pym 146, 19286). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Chi, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 146 ∧ verseTotal .Greek v0_5 = 19286 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:7 (Pym 85, 12915). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 85 ∧ verseTotal .Greek v0_6 = 12915 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:8 (Pym 133, 12837). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Beta, .Alpha, .Rho, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Alpha, .Pi, .Omicron, .Rho, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 133 ∧ verseTotal .Greek v0_7 = 12837 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:9 (Pym 108, 13968). -/
def v0_8 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 108 ∧ verseTotal .Greek v0_8 = 13968 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:10 (Pym 73, 7527). -/
def v0_9 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .Lambda, .Iota, .Kappa, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Rho, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 73 ∧ verseTotal .Greek v0_9 = 7527 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:11 (Pym 101, 16028). -/
def v0_10 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Upsilon, .Pi, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 101 ∧ verseTotal .Greek v0_10 = 16028 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:12 (Pym 163, 21146). -/
def v0_11 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Lambda, .Iota, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Eta],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 163 ∧ verseTotal .Greek v0_11 = 21146 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:13 (Pym 85, 9645). -/
def v0_12 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 85 ∧ verseTotal .Greek v0_12 = 9645 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:14 (Pym 94, 12237). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 94 ∧ verseTotal .Greek v0_13 = 12237 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:15 (Pym 72, 7275). -/
def v0_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Sigma, .Chi, .Eta, .Tau, .Epsilon]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 72 ∧ verseTotal .Greek v0_14 = 7275 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:16 (Pym 100, 8171). -/
def v0_15 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 100 ∧ verseTotal .Greek v0_15 = 8171 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:17 (Pym 102, 9941). -/
def v0_16 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Lambda, .Alpha, .Phi, .Rho, .Iota, .Alpha],
    [.Epsilon, .Chi, .Rho, .Eta, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Eta],
    [.Alpha],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Nu, .Alpha, .Iota],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 102 ∧ verseTotal .Greek v0_16 = 9941 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:18 (Pym 51, 5722). -/
def v0_17 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 51 ∧ verseTotal .Greek v0_17 = 5722 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:19 (Pym 117, 13446). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Omicron, .Upsilon, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 117 ∧ verseTotal .Greek v0_18 = 13446 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:20 (Pym 71, 8234). -/
def v0_19 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 71 ∧ verseTotal .Greek v0_19 = 8234 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:21 (Pym 48, 5568). -/
def v0_20 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 48 ∧ verseTotal .Greek v0_20 = 5568 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:22 (Pym 69, 7636). -/
def v0_21 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Rho, .Alpha, .Beta, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 69 ∧ verseTotal .Greek v0_21 = 7636 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:23 (Pym 84, 9484). -/
def v0_22 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omicron, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 84 ∧ verseTotal .Greek v0_22 = 9484 := ⟨rfl, rfl⟩

/-- 2 Corinthians 1:24 (Pym 78, 11699). -/
def v0_23 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 78 ∧ verseTotal .Greek v0_23 = 11699 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:1 (Pym 49, 5338). -/
def v0_24 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 49 ∧ verseTotal .Greek v0_24 = 5338 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:2 (Pym 55, 7508). -/
def v0_25 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Upsilon, .Pi, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 55 ∧ verseTotal .Greek v0_25 = 7508 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:3 (Pym 100, 15020). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta, .Nu],
    [.Sigma, .Chi, .Omega],
    [.Alpha, .Phi],
    [.Omega, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 100 ∧ verseTotal .Greek v0_26 = 15020 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:4 (Pym 120, 16098). -/
def v0_27 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 120 ∧ verseTotal .Greek v0_27 = 16098 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:5 (Pym 66, 5738). -/
def v0_28 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Rho, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 66 ∧ verseTotal .Greek v0_28 = 5738 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:6 (Pym 43, 7227). -/
def v0_29 : VerseOf .Greek := [
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omega, .Nu]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 43 ∧ verseTotal .Greek v0_29 = 7227 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:7 (Pym 87, 10084). -/
def v0_30 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Theta, .Eta],
    [.Omicron],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 87 ∧ verseTotal .Greek v0_30 = 10084 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:8 (Pym 36, 4468). -/
def v0_31 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 36 ∧ verseTotal .Greek v0_31 = 4468 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:9 (Pym 61, 6894). -/
def v0_32 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 61 ∧ verseTotal .Greek v0_32 = 6894 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:10 (Pym 74, 10712). -/
def v0_33 : VerseOf .Greek := [
    [.Omega],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron],
    [.Kappa, .Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Kappa, .Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 74 ∧ verseTotal .Greek v0_33 = 10712 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:11 (Pym 59, 6659). -/
def v0_34 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 59 ∧ verseTotal .Greek v0_34 = 6659 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:12 (Pym 72, 9702). -/
def v0_35 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 72 ∧ verseTotal .Greek v0_35 = 9702 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:13 (Pym 100, 10838). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Tau, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 100 ∧ verseTotal .Greek v0_36 = 10838 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:14 (Pym 100, 17789). -/
def v0_37 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Theta, .Rho, .Iota, .Alpha, .Mu, .Beta, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Sigma, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omega]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 100 ∧ verseTotal .Greek v0_37 = 17789 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:15 (Pym 63, 9233). -/
def v0_38 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Omega, .Delta, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 63 ∧ verseTotal .Greek v0_38 = 9233 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:16 (Pym 72, 7316). -/
def v0_39 : VerseOf .Greek := [
    [.Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Sigma, .Mu, .Eta],
    [.Epsilon, .Kappa],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Sigma, .Mu, .Eta],
    [.Epsilon, .Kappa],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 72 ∧ verseTotal .Greek v0_39 = 7316 := ⟨rfl, rfl⟩

/-- 2 Corinthians 2:17 (Pym 106, 12369). -/
def v0_40 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Pi, .Eta, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Iota, .Lambda, .Iota, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 106 ∧ verseTotal .Greek v0_40 = 12369 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:1 (Pym 83, 12430). -/
def v0_41 : VerseOf .Greek := [
    [.Alpha, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Mu, .Eta],
    [.Chi, .Rho, .Eta, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Alpha, .Tau, .Iota, .Kappa, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 83 ∧ verseTotal .Greek v0_41 = 12430 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:2 (Pym 97, 11163). -/
def v0_42 : VerseOf .Greek := [
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 97 ∧ verseTotal .Greek v0_42 = 11163 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:3 (Pym 141, 12869). -/
def v0_43 : VerseOf .Greek := [
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Upsilon, .Phi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Alpha, .Nu, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Alpha, .Xi, .Iota, .Nu],
    [.Lambda, .Iota, .Theta, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Alpha, .Xi, .Iota, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 141 ∧ verseTotal .Greek v0_43 = 12869 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:4 (Pym 50, 5909). -/
def v0_44 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 50 ∧ verseTotal .Greek v0_44 = 5909 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:5 (Pym 71, 10333). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 71 ∧ verseTotal .Greek v0_45 = 10333 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:6 (Pym 103, 8750). -/
def v0_46 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 103 ∧ verseTotal .Greek v0_46 = 8750 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:7 (Pym 165, 20145). -/
def v0_47 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Tau, .Upsilon, .Pi, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 165 ∧ verseTotal .Greek v0_47 = 20145 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:8 (Pym 45, 5184). -/
def v0_48 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 45 ∧ verseTotal .Greek v0_48 = 5184 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:9 (Pym 81, 6936). -/
def v0_49 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 81 ∧ verseTotal .Greek v0_49 = 6936 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:10 (Pym 74, 7895). -/
def v0_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 74 ∧ verseTotal .Greek v0_50 = 7895 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:11 (Pym 52, 3969). -/
def v0_51 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 52 ∧ verseTotal .Greek v0_51 = 3969 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:12 (Pym 44, 5292). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Chi, .Rho, .Omega, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 44 ∧ verseTotal .Greek v0_52 = 5292 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:13 (Pym 106, 13586). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 106 ∧ verseTotal .Greek v0_53 = 13586 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:14 (Pym 137, 15145). -/
def v0_54 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Omega, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 137 ∧ verseTotal .Greek v0_54 = 15145 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:15 (Pym 70, 7849). -/
def v0_55 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Nu, .Iota, .Kappa, .Alpha],
    [.Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 70 ∧ verseTotal .Greek v0_55 = 7849 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:16 (Pym 50, 4196). -/
def v0_56 : VerseOf .Greek := [
    [.Eta, .Nu, .Iota, .Kappa, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Alpha]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 50 ∧ verseTotal .Greek v0_56 = 4196 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:17 (Pym 49, 5380). -/
def v0_57 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 49 ∧ verseTotal .Greek v0_57 = 5380 := ⟨rfl, rfl⟩

/-- 2 Corinthians 3:18 (Pym 132, 13437). -/
def v0_58 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Omicron, .Pi, .Tau, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Omicron, .Rho, .Phi, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 132 ∧ verseTotal .Greek v0_58 = 13437 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:1 (Pym 60, 6315). -/
def v0_59 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Lambda, .Epsilon, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 60 ∧ verseTotal .Greek v0_59 = 6315 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:2 (Pym 174, 20928). -/
def v0_60 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Iota, .Pi, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 174 ∧ verseTotal .Greek v0_60 = 20928 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:3 (Pym 75, 6113). -/
def v0_61 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 75 ∧ verseTotal .Greek v0_61 = 6113 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:4 (Pym 128, 21392). -/
def v0_62 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Upsilon, .Phi, .Lambda, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 128 ∧ verseTotal .Greek v0_62 = 21392 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:5 (Pym 74, 10425). -/
def v0_63 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 74 ∧ verseTotal .Greek v0_63 = 10425 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:6 (Pym 112, 19186). -/
def v0_64 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Psi, .Epsilon, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Mu, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 112 ∧ verseTotal .Greek v0_64 = 19186 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:7 (Pym 88, 10279). -/
def v0_65 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Sigma, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 88 ∧ verseTotal .Greek v0_65 = 10279 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:8 (Pym 67, 6501). -/
def v0_66 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Alpha, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 67 ∧ verseTotal .Greek v0_66 = 6501 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:9 (Pym 63, 4297). -/
def v0_67 : VerseOf .Greek := [
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 63 ∧ verseTotal .Greek v0_67 = 4297 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:10 (Pym 88, 15038). -/
def v0_68 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 88 ∧ verseTotal .Greek v0_68 = 15038 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:11 (Pym 94, 9412). -/
def v0_69 : VerseOf .Greek := [
    [.Alpha, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Nu, .Eta, .Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 94 ∧ verseTotal .Greek v0_69 = 9412 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:12 (Pym 40, 4045). -/
def v0_70 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 40 ∧ verseTotal .Greek v0_70 = 4045 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:13 (Pym 99, 9873). -/
def v0_71 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 99 ∧ verseTotal .Greek v0_71 = 9873 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:14 (Pym 68, 6358). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 68 ∧ verseTotal .Greek v0_72 = 6358 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:15 (Pym 91, 10625). -/
def v0_73 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 91 ∧ verseTotal .Greek v0_73 = 10625 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:16 (Pym 88, 8680). -/
def v0_74 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Xi, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Epsilon, .Sigma, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 88 ∧ verseTotal .Greek v0_74 = 8680 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:17 (Pym 92, 9605). -/
def v0_75 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Alpha, .Upsilon, .Tau, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Phi, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 92 ∧ verseTotal .Greek v0_75 = 9605 := ⟨rfl, rfl⟩

/-- 2 Corinthians 4:18 (Pym 88, 7047). -/
def v0_76 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Iota, .Rho, .Alpha],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Alpha]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 88 ∧ verseTotal .Greek v0_76 = 7047 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:1 (Pym 113, 10290). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Eta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Theta, .Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 113 ∧ verseTotal .Greek v0_77 = 10290 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:2 (Pym 74, 8472). -/
def v0_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Iota, .Kappa, .Eta, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 74 ∧ verseTotal .Greek v0_78 = 8472 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:3 (Pym 38, 2784). -/
def v0_79 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 38 ∧ verseTotal .Greek v0_79 = 2784 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:4 (Pym 109, 11104). -/
def v0_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Kappa, .Eta, .Nu, .Epsilon, .Iota],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Beta, .Alpha, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Phi],
    [.Omega],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Theta, .Nu, .Eta, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 109 ∧ verseTotal .Greek v0_80 = 11104 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:5 (Pym 69, 7977). -/
def v0_81 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Rho, .Alpha, .Beta, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 69 ∧ verseTotal .Greek v0_81 = 7977 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:6 (Pym 76, 9767). -/
def v0_82 : VerseOf .Greek := [
    [.Theta, .Alpha, .Rho, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Kappa, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 76 ∧ verseTotal .Greek v0_82 = 9767 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:7 (Pym 36, 4029). -/
def v0_83 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 36 ∧ verseTotal .Greek v0_83 = 4029 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:8 (Pym 76, 6679). -/
def v0_84 : VerseOf .Greek := [
    [.Theta, .Alpha, .Rho, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Delta, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 76 ∧ verseTotal .Greek v0_84 = 6679 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:9 (Pym 67, 7142). -/
def v0_85 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Tau, .Iota, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 67 ∧ verseTotal .Greek v0_85 = 7142 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:10 (Pym 126, 14698). -/
def v0_86 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Omicron, .Mu, .Iota, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 126 ∧ verseTotal .Greek v0_86 = 14698 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:11 (Pym 106, 14125). -/
def v0_87 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 106 ∧ verseTotal .Greek v0_87 = 14125 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:12 (Pym 120, 16430). -/
def v0_88 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 120 ∧ verseTotal .Greek v0_88 = 16430 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:13 (Pym 38, 5016). -/
def v0_89 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 38 ∧ verseTotal .Greek v0_89 = 5016 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:14 (Pym 87, 9792). -/
def v0_90 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 87 ∧ verseTotal .Greek v0_90 = 9792 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:15 (Pym 87, 10494). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Nu, .Tau, .Iota]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 87 ∧ verseTotal .Greek v0_91 = 10494 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:16 (Pym 93, 9952). -/
def v0_92 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 93 ∧ verseTotal .Greek v0_92 = 9952 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:17 (Pym 60, 6773). -/
def v0_93 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 60 ∧ verseTotal .Greek v0_93 = 6773 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:18 (Pym 91, 9814). -/
def v0_94 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 91 ∧ verseTotal .Greek v0_94 = 9814 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:19 (Pym 115, 14834). -/
def v0_95 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 115 ∧ verseTotal .Greek v0_95 = 14834 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:20 (Pym 87, 13243). -/
def v0_96 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 87 ∧ verseTotal .Greek v0_96 = 13243 := ⟨rfl, rfl⟩

/-- 2 Corinthians 5:21 (Pym 79, 7909). -/
def v0_97 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 79 ∧ verseTotal .Greek v0_97 = 7909 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:1 (Pym 66, 6383). -/
def v0_98 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 66 ∧ verseTotal .Greek v0_98 = 6383 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:2 (Pym 103, 11709). -/
def v0_99 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Delta, .Epsilon, .Kappa, .Tau, .Omega],
    [.Epsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Omicron, .Eta, .Theta, .Eta, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 103 ∧ verseTotal .Greek v0_99 = 11709 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:3 (Pym 53, 2839). -/
def v0_100 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Mu, .Omega, .Mu, .Eta, .Theta, .Eta],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 53 ∧ verseTotal .Greek v0_100 = 2839 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:4 (Pym 92, 10290). -/
def v0_101 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 92 ∧ verseTotal .Greek v0_101 = 10290 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:5 (Pym 65, 5158). -/
def v0_102 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 65 ∧ verseTotal .Greek v0_102 = 5158 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:6 (Pym 73, 8351). -/
def v0_103 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Nu, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omega]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 73 ∧ verseTotal .Greek v0_103 = 8351 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:7 (Pym 73, 9623). -/
def v0_104 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Pi, .Lambda, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 73 ∧ verseTotal .Greek v0_104 = 9623 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:8 (Pym 59, 5058). -/
def v0_105 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Upsilon, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 59 ∧ verseTotal .Greek v0_105 = 5058 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:9 (Pym 89, 9533). -/
def v0_106 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 89 ∧ verseTotal .Greek v0_106 = 9533 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:10 (Pym 87, 13138). -/
def v0_107 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 87 ∧ verseTotal .Greek v0_107 = 13138 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:11 (Pym 57, 6532). -/
def v0_108 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Iota, .Omicron, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Alpha, .Tau, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 57 ∧ verseTotal .Greek v0_108 = 6532 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:12 (Pym 56, 8519). -/
def v0_109 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 56 ∧ verseTotal .Greek v0_109 = 8519 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:13 (Pym 52, 6169). -/
def v0_110 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Mu, .Iota, .Sigma, .Theta, .Iota, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Pi, .Lambda, .Alpha, .Tau, .Upsilon, .Nu, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 52 ∧ verseTotal .Greek v0_110 = 6169 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:14 (Pym 88, 10178). -/
def v0_111 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Zeta, .Upsilon, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Phi, .Omega, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 88 ∧ verseTotal .Greek v0_111 = 10178 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:15 (Pym 57, 8875). -/
def v0_112 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Epsilon, .Lambda, .Iota, .Alpha, .Rho],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 57 ∧ verseTotal .Greek v0_112 = 8875 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:16 (Pym 151, 18371). -/
def v0_113 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Omega],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 151 ∧ verseTotal .Greek v0_113 = 18371 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:17 (Pym 86, 8328). -/
def v0_114 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Iota, .Sigma, .Delta, .Epsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 86 ∧ verseTotal .Greek v0_114 = 8328 := ⟨rfl, rfl⟩

/-- 2 Corinthians 6:18 (Pym 81, 7809). -/
def v0_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 81 ∧ verseTotal .Greek v0_115 = 7809 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:1 (Pym 121, 15634). -/
def v0_116 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Lambda, .Upsilon, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 121 ∧ verseTotal .Greek v0_116 = 15634 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:2 (Pym 65, 5793). -/
def v0_117 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Eta, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 65 ∧ verseTotal .Greek v0_117 = 5793 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:3 (Pym 82, 7875). -/
def v0_118 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Nu]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 82 ∧ verseTotal .Greek v0_118 = 7875 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:4 (Pym 111, 12568). -/
def v0_119 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 111 ∧ verseTotal .Greek v0_119 = 12568 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:5 (Pym 103, 10019). -/
def v0_120 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Iota]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 103 ∧ verseTotal .Greek v0_120 = 10019 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:6 (Pym 63, 6705). -/
def v0_121 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Iota, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 63 ∧ verseTotal .Greek v0_121 = 6705 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:7 (Pym 147, 16351). -/
def v0_122 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Delta, .Upsilon, .Rho, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Chi, .Alpha, .Rho, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 147 ∧ verseTotal .Greek v0_122 = 16351 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:8 (Pym 108, 9480). -/
def v0_123 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Mu, .Epsilon, .Lambda, .Omicron, .Mu, .Eta, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 108 ∧ verseTotal .Greek v0_123 = 9480 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:9 (Pym 96, 10122). -/
def v0_124 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 96 ∧ verseTotal .Greek v0_124 = 10122 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:10 (Pym 92, 7918). -/
def v0_125 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 92 ∧ verseTotal .Greek v0_125 = 7918 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:11 (Pym 182, 15665). -/
def v0_126 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Omicron, .Sigma, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Eta, .Lambda, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 182 ∧ verseTotal .Greek v0_126 = 15665 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:12 (Pym 135, 16569). -/
def v0_127 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 135 ∧ verseTotal .Greek v0_127 = 16569 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:13 (Pym 122, 14673). -/
def v0_128 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Pi, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 122 ∧ verseTotal .Greek v0_128 = 14673 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:14 (Pym 119, 15265). -/
def v0_129 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Iota, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 119 ∧ verseTotal .Greek v0_129 = 15265 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:15 (Pym 111, 15081). -/
def v0_130 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 111 ∧ verseTotal .Greek v0_130 = 15081 := ⟨rfl, rfl⟩

/-- 2 Corinthians 7:16 (Pym 26, 3952). -/
def v0_131 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Alpha, .Rho, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 26 ∧ verseTotal .Greek v0_131 = 3952 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:1 (Pym 79, 7210). -/
def v0_132 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 79 ∧ verseTotal .Greek v0_132 = 7210 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:2 (Pym 113, 16642). -/
def v0_133 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Beta, .Alpha, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 113 ∧ verseTotal .Greek v0_133 = 16642 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:3 (Pym 45, 4672). -/
def v0_134 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Omicron, .Iota]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 45 ∧ verseTotal .Greek v0_134 = 4672 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:4 (Pym 84, 9181). -/
def v0_135 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 84 ∧ verseTotal .Greek v0_135 = 9181 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:5 (Pym 71, 9403). -/
def v0_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Lambda, .Pi, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 71 ∧ verseTotal .Greek v0_136 = 9403 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:6 (Pym 85, 9457). -/
def v0_137 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Nu, .Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 85 ∧ verseTotal .Greek v0_137 = 9457 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:7 (Pym 115, 12520). -/
def v0_138 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 115 ∧ verseTotal .Greek v0_138 = 12520 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:8 (Pym 78, 8539). -/
def v0_139 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Omega, .Nu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 78 ∧ verseTotal .Greek v0_139 = 8539 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:9 (Pym 108, 17823). -/
def v0_140 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Omega, .Chi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Pi, .Tau, .Omega, .Chi, .Epsilon, .Iota, .Alpha],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 108 ∧ verseTotal .Greek v0_140 = 17823 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:10 (Pym 101, 11129). -/
def v0_141 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Nu, .Eta, .Rho, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Epsilon, .Rho, .Upsilon, .Sigma, .Iota]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 101 ∧ verseTotal .Greek v0_141 = 11129 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:11 (Pym 88, 9485). -/
def v0_142 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 88 ∧ verseTotal .Greek v0_142 = 9485 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:12 (Pym 58, 5336). -/
def v0_143 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 58 ∧ verseTotal .Greek v0_143 = 5336 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:13 (Pym 43, 4185). -/
def v0_144 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Xi],
    [.Iota, .Sigma, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 43 ∧ verseTotal .Greek v0_144 = 4185 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:14 (Pym 114, 15930). -/
def v0_145 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Sigma, .Omicron, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 114 ∧ verseTotal .Greek v0_145 = 15930 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:15 (Pym 60, 5755). -/
def v0_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Omicron],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Alpha, .Tau, .Tau, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 60 ∧ verseTotal .Greek v0_146 = 5755 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:16 (Pym 59, 9765). -/
def v0_147 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Tau, .Iota, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 59 ∧ verseTotal .Greek v0_147 = 9765 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:17 (Pym 73, 7682). -/
def v0_148 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 73 ∧ verseTotal .Greek v0_148 = 7682 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:18 (Pym 75, 10988). -/
def v0_149 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Sigma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 75 ∧ verseTotal .Greek v0_149 = 10988 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:19 (Pym 136, 18472). -/
def v0_150 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Tau, .Omicron, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Phi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 136 ∧ verseTotal .Greek v0_150 = 18472 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:20 (Pym 71, 9163). -/
def v0_151 : VerseOf .Greek := [
    [.Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Omega, .Mu, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Delta, .Rho, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Phi],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 71 ∧ verseTotal .Greek v0_151 = 9163 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:21 (Pym 59, 6954). -/
def v0_152 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 59 ∧ verseTotal .Greek v0_152 = 6954 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:22 (Pym 125, 11720). -/
def v0_153 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 125 ∧ verseTotal .Greek v0_153 = 11720 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:23 (Pym 87, 11112). -/
def v0_154 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Iota, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 87 ∧ verseTotal .Greek v0_154 = 11112 := ⟨rfl, rfl⟩

/-- 2 Corinthians 8:24 (Pym 96, 14464). -/
def v0_155 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 96 ∧ verseTotal .Greek v0_155 = 14464 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:1 (Pym 67, 6584). -/
def v0_156 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 67 ∧ verseTotal .Greek v0_156 = 6584 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:2 (Pym 113, 13823). -/
def v0_157 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Epsilon, .Rho, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Epsilon, .Theta, .Iota, .Sigma, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 113 ∧ verseTotal .Greek v0_157 = 13823 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:3 (Pym 100, 14543). -/
def v0_158 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Nu, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Eta, .Tau, .Epsilon]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 100 ∧ verseTotal .Greek v0_158 = 14543 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:4 (Pym 114, 14758). -/
def v0_159 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 114 ∧ verseTotal .Greek v0_159 = 14758 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:5 (Pym 160, 17318). -/
def v0_160 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Omega, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 160 ∧ verseTotal .Greek v0_160 = 17318 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:6 (Pym 88, 9546). -/
def v0_161 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 88 ∧ verseTotal .Greek v0_161 = 9546 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:7 (Pym 72, 5331). -/
def v0_162 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Kappa],
    [.Lambda, .Upsilon, .Pi, .Eta, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .SigmaFinal],
    [.Iota, .Lambda, .Alpha, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omicron, .Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 72 ∧ verseTotal .Greek v0_162 = 5331 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:8 (Pym 109, 10127). -/
def v0_163 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Rho, .Kappa, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 109 ∧ verseTotal .Greek v0_163 = 10127 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:9 (Pym 73, 7699). -/
def v0_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Eta, .Sigma, .Iota, .Nu],
    [.Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 73 ∧ verseTotal .Greek v0_164 = 7699 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:10 (Pym 118, 14331). -/
def v0_165 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Omicron, .Rho, .Eta, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Xi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 118 ∧ verseTotal .Greek v0_165 = 14331 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:11 (Pym 74, 8749). -/
def v0_166 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 74 ∧ verseTotal .Greek v0_166 = 8749 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:12 (Pym 123, 17005). -/
def v0_167 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Alpha],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 123 ∧ verseTotal .Greek v0_167 = 17005 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:13 (Pym 145, 16461). -/
def v0_168 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 145 ∧ verseTotal .Greek v0_168 = 16461 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:14 (Pym 75, 11016). -/
def v0_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 75 ∧ verseTotal .Greek v0_169 = 11016 := ⟨rfl, rfl⟩

/-- 2 Corinthians 9:15 (Pym 36, 6518). -/
def v0_170 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Delta, .Iota, .Eta, .Gamma, .Eta, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 36 ∧ verseTotal .Greek v0_170 = 6518 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:1 (Pym 115, 15266). -/
def v0_171 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Theta, .Alpha, .Rho, .Rho, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 115 ∧ verseTotal .Greek v0_171 = 15266 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:2 (Pym 107, 9781). -/
def v0_172 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Theta, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Lambda, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 107 ∧ verseTotal .Greek v0_172 = 9781 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:3 (Pym 46, 4636). -/
def v0_173 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 46 ∧ verseTotal .Greek v0_173 = 4636 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:4 (Pym 94, 12869). -/
def v0_174 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Pi, .Lambda, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Chi, .Upsilon, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 94 ∧ verseTotal .Greek v0_174 = 12869 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:5 (Pym 92, 13133). -/
def v0_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Upsilon, .Psi, .Omega, .Mu, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 92 ∧ verseTotal .Greek v0_175 = 13133 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:6 (Pym 62, 6814). -/
def v0_176 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omega],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Eta]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 62 ∧ verseTotal .Greek v0_176 = 6814 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:7 (Pym 111, 16847). -/
def v0_177 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 111 ∧ verseTotal .Greek v0_177 = 16847 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:8 (Pym 117, 13632). -/
def v0_178 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omega, .Mu, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 117 ∧ verseTotal .Greek v0_178 = 13632 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:9 (Pym 40, 6107). -/
def v0_179 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Delta, .Omicron, .Xi, .Omega],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa, .Phi, .Omicron, .Beta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 40 ∧ verseTotal .Greek v0_179 = 6107 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:10 (Pym 89, 8620). -/
def v0_180 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Beta, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 89 ∧ verseTotal .Greek v0_180 = 8620 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:11 (Pym 84, 12947). -/
def v0_181 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omicron],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Epsilon, .Rho, .Gamma, .Omega]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 84 ∧ verseTotal .Greek v0_181 = 12947 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:12 (Pym 140, 19785). -/
def v0_182 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Lambda, .Mu, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Iota, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 140 ∧ verseTotal .Greek v0_182 = 19785 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:13 (Pym 103, 10683). -/
def v0_183 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Mu, .Epsilon, .Tau, .Rho, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Nu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Iota, .Kappa, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 103 ∧ verseTotal .Greek v0_183 = 10683 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:14 (Pym 95, 14033). -/
def v0_184 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Phi, .Iota, .Kappa, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 95 ∧ verseTotal .Greek v0_184 = 14033 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:15 (Pym 130, 14292). -/
def v0_185 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Mu, .Epsilon, .Tau, .Rho, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Nu, .Omicron, .Nu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 130 ∧ verseTotal .Greek v0_185 = 14292 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:16 (Pym 74, 7839). -/
def v0_186 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Nu, .Omicron, .Nu, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 74 ∧ verseTotal .Greek v0_186 = 7839 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:17 (Pym 28, 5681). -/
def v0_187 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Omega]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 28 ∧ verseTotal .Greek v0_187 = 5681 := ⟨rfl, rfl⟩

/-- 2 Corinthians 10:18 (Pym 64, 7350). -/
def v0_188 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 64 ∧ verseTotal .Greek v0_188 = 7350 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:1 (Pym 53, 5727). -/
def v0_189 : VerseOf .Greek := [
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Iota, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 53 ∧ verseTotal .Greek v0_189 = 5727 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:2 (Pym 74, 8899). -/
def v0_190 : VerseOf .Greek := [
    [.Zeta, .Eta, .Lambda, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Lambda, .Omega],
    [.Eta, .Rho, .Mu, .Omicron, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Gamma, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 74 ∧ verseTotal .Greek v0_190 = 8899 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:3 (Pym 118, 15913). -/
def v0_191 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Phi, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Theta, .Alpha, .Rho, .Eta],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 118 ∧ verseTotal .Greek v0_191 = 15913 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:4 (Pym 127, 10931). -/
def v0_192 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Eta],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 127 ∧ verseTotal .Greek v0_192 = 10931 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:5 (Pym 48, 4978). -/
def v0_193 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 48 ∧ verseTotal .Greek v0_193 = 4978 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:6 (Pym 69, 9318). -/
def v0_194 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 69 ∧ verseTotal .Greek v0_194 = 9318 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:7 (Pym 91, 10789). -/
def v0_195 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 91 ∧ verseTotal .Greek v0_195 = 10789 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:8 (Pym 53, 6547). -/
def v0_196 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Upsilon, .Lambda, .Eta, .Sigma, .Alpha],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Omicron, .Psi, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 53 ∧ verseTotal .Greek v0_196 = 6547 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:9 (Pym 152, 15209). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Rho, .Kappa, .Eta, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Beta, .Alpha, .Rho, .Eta],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Omega]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 152 ∧ verseTotal .Greek v0_197 = 15209 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:10 (Pym 81, 9155). -/
def v0_198 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Upsilon],
    [.Phi, .Rho, .Alpha, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Mu, .Alpha, .Sigma, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 81 ∧ verseTotal .Greek v0_198 = 9155 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:11 (Pym 30, 3214). -/
def v0_199 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 30 ∧ verseTotal .Greek v0_199 = 3214 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:12 (Pym 90, 14275). -/
def v0_200 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Psi, .Omega],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Mu, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 90 ∧ verseTotal .Greek v0_200 = 14275 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:13 (Pym 77, 9041). -/
def v0_201 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .Iota],
    [.Delta, .Omicron, .Lambda, .Iota, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 77 ∧ verseTotal .Greek v0_201 = 9041 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:14 (Pym 57, 6925). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 57 ∧ verseTotal .Greek v0_202 = 6925 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:15 (Pym 96, 11346). -/
def v0_203 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Omega, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 96 ∧ verseTotal .Greek v0_203 = 11346 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:16 (Pym 84, 8319). -/
def v0_204 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon],
    [.Kappa, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Alpha],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 84 ∧ verseTotal .Greek v0_204 = 8319 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:17 (Pym 66, 11059). -/
def v0_205 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 66 ∧ verseTotal .Greek v0_205 = 11059 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:18 (Pym 42, 5390). -/
def v0_206 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 42 ∧ verseTotal .Greek v0_206 = 5390 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:19 (Pym 39, 6192). -/
def v0_207 : VerseOf .Greek := [
    [.Eta, .Delta, .Epsilon, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 39 ∧ verseTotal .Greek v0_207 = 6192 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:20 (Pym 96, 8792). -/
def v0_208 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 96 ∧ verseTotal .Greek v0_208 = 8792 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:21 (Pym 73, 9758). -/
def v0_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta],
    [.Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Lambda, .Mu, .Omega],
    [.Kappa, .Alpha, .Gamma, .Omega]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 73 ∧ verseTotal .Greek v0_209 = 9758 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:22 (Pym 56, 4736). -/
def v0_210 : VerseOf .Greek := [
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 56 ∧ verseTotal .Greek v0_210 = 4736 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:23 (Pym 123, 15650). -/
def v0_211 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 123 ∧ verseTotal .Greek v0_211 = 15650 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:24 (Pym 45, 4254). -/
def v0_212 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 45 ∧ verseTotal .Greek v0_212 = 4254 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:25 (Pym 66, 6714). -/
def v0_213 : VerseOf .Greek := [
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Alpha, .Beta, .Delta, .Iota, .Sigma, .Theta, .Eta, .Nu],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Lambda, .Iota, .Theta, .Alpha, .Sigma, .Theta, .Eta, .Nu],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Upsilon, .Alpha, .Gamma, .Eta, .Sigma, .Alpha],
    [.Nu, .Upsilon, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Upsilon, .Theta, .Omega],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Alpha]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 66 ∧ verseTotal .Greek v0_213 = 6714 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:26 (Pym 157, 14996). -/
def v0_214 : VerseOf .Greek := [
    [.Omicron, .Delta, .Omicron, .Iota, .Pi, .Omicron, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omega, .Nu],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Eta, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Iota, .Alpha],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 157 ∧ verseTotal .Greek v0_214 = 14996 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:27 (Pym 84, 9828). -/
def v0_215 : VerseOf .Greek := [
    [.Kappa, .Omicron, .Pi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Chi, .Theta, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Iota, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Psi, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Psi, .Upsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .Tau, .Iota]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 84 ∧ verseTotal .Greek v0_215 = 9828 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:28 (Pym 64, 8690). -/
def v0_216 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Pi, .Alpha, .Sigma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 64 ∧ verseTotal .Greek v0_216 = 8690 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:29 (Pym 55, 5955). -/
def v0_217 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 55 ∧ verseTotal .Greek v0_217 = 5955 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:30 (Pym 41, 4426). -/
def v0_218 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 41 ∧ verseTotal .Greek v0_218 = 4426 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:31 (Pym 70, 9804). -/
def v0_219 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 70 ∧ verseTotal .Greek v0_219 = 9804 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:32 (Pym 68, 7898). -/
def v0_220 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Omicron],
    [.Epsilon, .Theta, .Nu, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Rho, .Omicron, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Nu],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 68 ∧ verseTotal .Greek v0_220 = 7898 := ⟨rfl, rfl⟩

/-- 2 Corinthians 11:33 (Pym 69, 8243). -/
def v0_221 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Upsilon, .Rho, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Gamma, .Alpha, .Nu, .Eta],
    [.Epsilon, .Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 69 ∧ verseTotal .Greek v0_221 = 8243 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:1 (Pym 67, 7586). -/
def v0_222 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 67 ∧ verseTotal .Greek v0_222 = 7586 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:2 (Pym 130, 18573). -/
def v0_223 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Epsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 130 ∧ verseTotal .Greek v0_223 = 18573 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:3 (Pym 74, 10171). -/
def v0_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 74 ∧ verseTotal .Greek v0_224 = 10171 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:4 (Pym 69, 6276). -/
def v0_225 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Rho, .Pi, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Iota, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Rho, .Rho, .Eta, .Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 69 ∧ verseTotal .Greek v0_225 = 6276 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:5 (Pym 70, 9075). -/
def v0_226 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 70 ∧ verseTotal .Greek v0_226 = 9075 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:6 (Pym 109, 10392). -/
def v0_227 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Phi, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Rho, .Omega],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 109 ∧ verseTotal .Greek v0_227 = 10392 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:7 (Pym 109, 11299). -/
def v0_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Omega, .Nu],
    [.Delta, .Iota, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Iota, .Rho, .Omega, .Mu, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Lambda, .Omicron, .Psi],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Phi, .Iota, .Zeta, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Iota, .Rho, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 109 ∧ verseTotal .Greek v0_228 = 11299 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:8 (Pym 48, 5564). -/
def v0_229 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 48 ∧ verseTotal .Greek v0_229 = 5564 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:9 (Pym 139, 12929). -/
def v0_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Eta, .Delta, .Iota, .Sigma, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Eta],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 139 ∧ verseTotal .Greek v0_230 = 12929 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:10 (Pym 104, 12281). -/
def v0_231 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Beta, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Epsilon, .Nu, .Omicron, .Chi, .Omega, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 104 ∧ verseTotal .Greek v0_231 = 12281 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:11 (Pym 108, 14734). -/
def v0_232 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha],
    [.Alpha, .Phi, .Rho, .Omega, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 108 ∧ verseTotal .Greek v0_232 = 14734 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:12 (Pym 85, 7261). -/
def v0_233 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Gamma, .Alpha, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 85 ∧ verseTotal .Greek v0_233 = 7261 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:13 (Pym 101, 11997). -/
def v0_234 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Eta, .Sigma, .Sigma, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Rho, .Kappa, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 101 ∧ verseTotal .Greek v0_234 = 11997 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:14 (Pym 143, 18233). -/
def v0_235 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omega],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Rho, .Kappa, .Eta, .Sigma, .Omega],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Eta, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 143 ∧ verseTotal .Greek v0_235 = 18233 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:15 (Pym 90, 13722). -/
def v0_236 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Eta, .Delta, .Iota, .Sigma, .Tau, .Alpha],
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Psi, .Upsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Eta, .Sigma, .Sigma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 90 ∧ verseTotal .Greek v0_236 = 13722 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:16 (Pym 59, 8641). -/
def v0_237 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Alpha, .Rho, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 59 ∧ verseTotal .Greek v0_237 = 8641 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:17 (Pym 48, 5588). -/
def v0_238 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 48 ∧ verseTotal .Greek v0_238 = 5588 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:18 (Pym 115, 14071). -/
def v0_239 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Tau, .Iota, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Chi, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 115 ∧ verseTotal .Greek v0_239 = 14071 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:19 (Pym 97, 10197). -/
def v0_240 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 97 ∧ verseTotal .Greek v0_240 = 10197 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:20 (Pym 135, 19256). -/
def v0_241 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Theta, .Upsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Iota, .Alpha, .Iota],
    [.Psi, .Iota, .Theta, .Upsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Phi, .Upsilon, .Sigma, .Iota, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Iota]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 135 ∧ verseTotal .Greek v0_241 = 19256 := ⟨rfl, rfl⟩

/-- 2 Corinthians 12:21 (Pym 140, 13715). -/
def v0_242 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Eta],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Eta, .Sigma, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Eta, .Mu, .Alpha, .Rho, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Alpha, .Nu]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 140 ∧ verseTotal .Greek v0_242 = 13715 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:1 (Pym 73, 10033). -/
def v0_243 : VerseOf .Greek := [
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Rho, .Eta, .Mu, .Alpha]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 73 ∧ verseTotal .Greek v0_243 = 10033 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:2 (Pym 113, 12711). -/
def v0_244 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Lambda, .Epsilon, .Gamma, .Omega],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Mu, .Alpha, .Rho, .Tau, .Eta, .Kappa, .Omicron, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Phi, .Epsilon, .Iota, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 113 ∧ verseTotal .Greek v0_244 = 12711 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:3 (Pym 79, 8001). -/
def v0_245 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 79 ∧ verseTotal .Greek v0_245 = 8001 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:4 (Pym 112, 12832). -/
def v0_246 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Eta],
    [.Epsilon, .Kappa],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 112 ∧ verseTotal .Greek v0_246 = 12832 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:5 (Pym 112, 12993). -/
def v0_247 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta, .Tau, .Iota],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 112 ∧ verseTotal .Greek v0_247 = 12993 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:6 (Pym 43, 4251). -/
def v0_248 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 43 ∧ verseTotal .Greek v0_248 = 4251 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:7 (Pym 114, 10726). -/
def v0_249 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota],
    [.Phi, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota],
    [.Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 114 ∧ verseTotal .Greek v0_249 = 10726 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:8 (Pym 49, 3907). -/
def v0_250 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 49 ∧ verseTotal .Greek v0_250 = 3907 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:9 (Pym 79, 9577). -/
def v0_251 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 79 ∧ verseTotal .Greek v0_251 = 9577 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:10 (Pym 112, 14059). -/
def v0_252 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Tau, .Omicron, .Mu, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Omega, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 112 ∧ verseTotal .Greek v0_252 = 14059 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:11 (Pym 107, 9898). -/
def v0_253 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 107 ∧ verseTotal .Greek v0_253 = 9898 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:12 (Pym 58, 5405). -/
def v0_254 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 58 ∧ verseTotal .Greek v0_254 = 5405 := ⟨rfl, rfl⟩

/-- 2 Corinthians 13:13 (Pym 86, 12810). -/
def v0_255 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 86 ∧ verseTotal .Greek v0_255 = 12810 := ⟨rfl, rfl⟩
