/-!
# The Tapestry — NT 02-Mk, part 1 of 2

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


/-- Mark 1:1 (Pym 29, 4774). -/
def v0_0 : VerseOf .Greek := [
    [.Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 29 ∧ verseTotal .Greek v0_0 = 4774 := ⟨rfl, rfl⟩

/-- Mark 1:2 (Pym 96, 13541). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 96 ∧ verseTotal .Greek v0_1 = 13541 := ⟨rfl, rfl⟩

/-- Mark 1:3 (Pym 72, 10514). -/
def v0_2 : VerseOf .Greek := [
    [.Phi, .Omega, .Nu, .Eta],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Beta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 72 ∧ verseTotal .Greek v0_2 = 10514 := ⟨rfl, rfl⟩

/-- Mark 1:4 (Pym 74, 9565). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 74 ∧ verseTotal .Greek v0_3 = 9565 := ⟨rfl, rfl⟩

/-- Mark 1:5 (Pym 132, 15646). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Chi, .Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Eta],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omega],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 132 ∧ verseTotal .Greek v0_4 = 15646 := ⟨rfl, rfl⟩

/-- Mark 1:6 (Pym 100, 10130). -/
def v0_5 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Delta, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Nu, .Eta, .Nu],
    [.Delta, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota, .Nu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Theta, .Omega, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Iota],
    [.Alpha, .Gamma, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 100 ∧ verseTotal .Greek v0_5 = 10130 := ⟨rfl, rfl⟩

/-- Mark 1:7 (Pym 99, 15467). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Mu, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 99 ∧ verseTotal .Greek v0_6 = 15467 := ⟨rfl, rfl⟩

/-- Mark 1:8 (Pym 53, 6747). -/
def v0_7 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 53 ∧ verseTotal .Greek v0_7 = 6747 := ⟨rfl, rfl⟩

/-- Mark 1:9 (Pym 100, 7604). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Tau],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 100 ∧ verseTotal .Greek v0_8 = 7604 := ⟨rfl, rfl⟩

/-- Mark 1:10 (Pym 97, 12136). -/
def v0_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Sigma, .Chi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 97 ∧ verseTotal .Greek v0_9 = 12136 := ⟨rfl, rfl⟩

/-- Mark 1:11 (Pym 60, 8124). -/
def v0_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 60 ∧ verseTotal .Greek v0_10 = 8124 := ⟨rfl, rfl⟩

/-- Mark 1:12 (Pym 41, 3761). -/
def v0_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 41 ∧ verseTotal .Greek v0_11 = 3761 := ⟨rfl, rfl⟩

/-- Mark 1:13 (Pym 99, 10500). -/
def v0_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Theta, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 99 ∧ verseTotal .Greek v0_12 = 10500 := ⟨rfl, rfl⟩

/-- Mark 1:14 (Pym 84, 8218). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 84 ∧ verseTotal .Greek v0_13 = 8218 := ⟨rfl, rfl⟩

/-- Mark 1:15 (Pym 89, 9369). -/
def v0_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 89 ∧ verseTotal .Greek v0_14 = 9369 := ⟨rfl, rfl⟩

/-- Mark 1:16 (Pym 112, 9425). -/
def v0_15 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 112 ∧ verseTotal .Greek v0_15 = 9425 := ⟨rfl, rfl⟩

/-- Mark 1:17 (Pym 69, 8773). -/
def v0_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 69 ∧ verseTotal .Greek v0_16 = 8773 := ⟨rfl, rfl⟩

/-- Mark 1:18 (Pym 38, 5509). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 38 ∧ verseTotal .Greek v0_17 = 5509 := ⟨rfl, rfl⟩

/-- Mark 1:19 (Pym 106, 12632). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 106 ∧ verseTotal .Greek v0_18 = 12632 := ⟨rfl, rfl⟩

/-- Mark 1:20 (Pym 96, 14865). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 96 ∧ verseTotal .Greek v0_19 = 14865 := ⟨rfl, rfl⟩

/-- Mark 1:21 (Pym 73, 7208). -/
def v0_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 73 ∧ verseTotal .Greek v0_20 = 7208 := ⟨rfl, rfl⟩

/-- Mark 1:22 (Pym 84, 12064). -/
def v0_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 84 ∧ verseTotal .Greek v0_21 = 12064 := ⟨rfl, rfl⟩

/-- Mark 1:23 (Pym 65, 8288). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 65 ∧ verseTotal .Greek v0_22 = 8288 := ⟨rfl, rfl⟩

/-- Mark 1:24 (Pym 71, 5848). -/
def v0_23 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Eta, .Nu, .Epsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 71 ∧ verseTotal .Greek v0_23 = 5848 := ⟨rfl, rfl⟩

/-- Mark 1:25 (Pym 53, 7139). -/
def v0_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Phi, .Iota, .Mu, .Omega, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 53 ∧ verseTotal .Greek v0_24 = 7139 := ⟨rfl, rfl⟩

/-- Mark 1:26 (Pym 69, 7701). -/
def v0_25 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Alpha, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 69 ∧ verseTotal .Greek v0_25 = 7701 := ⟨rfl, rfl⟩

/-- Mark 1:27 (Pym 142, 16352). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Mu, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 142 ∧ verseTotal .Greek v0_26 = 16352 := ⟨rfl, rfl⟩

/-- Mark 1:28 (Pym 64, 7332). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 64 ∧ verseTotal .Greek v0_27 = 7332 := ⟨rfl, rfl⟩

/-- Mark 1:29 (Pym 87, 9970). -/
def v0_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 87 ∧ verseTotal .Greek v0_28 = 9970 := ⟨rfl, rfl⟩

/-- Mark 1:30 (Pym 65, 8442). -/
def v0_29 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 65 ∧ verseTotal .Greek v0_29 = 8442 := ⟨rfl, rfl⟩

/-- Mark 1:31 (Pym 80, 8426). -/
def v0_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 80 ∧ verseTotal .Greek v0_30 = 8426 := ⟨rfl, rfl⟩

/-- Mark 1:32 (Pym 87, 10491). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Upsilon],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 87 ∧ verseTotal .Greek v0_31 = 10491 := ⟨rfl, rfl⟩

/-- Mark 1:33 (Pym 38, 2822). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 38 ∧ verseTotal .Greek v0_32 = 2822 := ⟨rfl, rfl⟩

/-- Mark 1:34 (Pym 114, 8841). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Phi, .Iota, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 114 ∧ verseTotal .Greek v0_33 = 8841 := ⟨rfl, rfl⟩

/-- Mark 1:35 (Pym 70, 6299). -/
def v0_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Iota],
    [.Epsilon, .Nu, .Nu, .Upsilon, .Chi, .Alpha],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Chi, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 70 ∧ verseTotal .Greek v0_34 = 6299 := ⟨rfl, rfl⟩

/-- Mark 1:36 (Pym 36, 4834). -/
def v0_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Delta, .Iota, .Omega, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 36 ∧ verseTotal .Greek v0_35 = 4834 := ⟨rfl, rfl⟩

/-- Mark 1:37 (Pym 47, 6043). -/
def v0_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 47 ∧ verseTotal .Greek v0_36 = 6043 := ⟨rfl, rfl⟩

/-- Mark 1:38 (Pym 85, 9319). -/
def v0_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Omicron, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 85 ∧ verseTotal .Greek v0_37 = 9319 := ⟨rfl, rfl⟩

/-- Mark 1:39 (Pym 76, 8159). -/
def v0_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 76 ∧ verseTotal .Greek v0_38 = 8159 := ⟨rfl, rfl⟩

/-- Mark 1:40 (Pym 89, 10641). -/
def v0_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Nu, .Upsilon, .Pi, .Epsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 89 ∧ verseTotal .Greek v0_39 = 10641 := ⟨rfl, rfl⟩

/-- Mark 1:41 (Pym 65, 7650). -/
def v0_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Tau, .Iota]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 65 ∧ verseTotal .Greek v0_40 = 7650 := ⟨rfl, rfl⟩

/-- Mark 1:42 (Pym 41, 3098). -/
def v0_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Lambda, .Epsilon, .Pi, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 41 ∧ verseTotal .Greek v0_41 = 3098 := ⟨rfl, rfl⟩

/-- Mark 1:43 (Pym 39, 4296). -/
def v0_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Rho, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 39 ∧ verseTotal .Greek v0_42 = 4296 := ⟨rfl, rfl⟩

/-- Mark 1:44 (Pym 128, 13131). -/
def v0_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Rho, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 128 ∧ verseTotal .Greek v0_43 = 13131 := ⟨rfl, rfl⟩

/-- Mark 1:45 (Pym 150, 15017). -/
def v0_44 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Phi, .Eta, .Mu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Pi],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Theta, .Epsilon, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 150 ∧ verseTotal .Greek v0_44 = 15017 := ⟨rfl, rfl⟩

/-- Mark 2:1 (Pym 58, 6341). -/
def v0_45 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Delta, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 58 ∧ verseTotal .Greek v0_45 = 6341 := ⟨rfl, rfl⟩

/-- Mark 2:2 (Pym 76, 8562). -/
def v0_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Chi, .Omega, .Rho, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 76 ∧ verseTotal .Greek v0_46 = 8562 := ⟨rfl, rfl⟩

/-- Mark 2:3 (Pym 59, 7332). -/
def v0_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 59 ∧ verseTotal .Greek v0_47 = 7332 := ⟨rfl, rfl⟩

/-- Mark 2:4 (Pym 123, 13277). -/
def v0_48 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Eta, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Rho, .Upsilon, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Omega, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 123 ∧ verseTotal .Greek v0_48 = 13277 := ⟨rfl, rfl⟩

/-- Mark 2:5 (Pym 72, 9823). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 72 ∧ verseTotal .Greek v0_49 = 9823 := ⟨rfl, rfl⟩

/-- Mark 2:6 (Pym 73, 6450). -/
def v0_50 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 73 ∧ verseTotal .Greek v0_50 = 6450 := ⟨rfl, rfl⟩

/-- Mark 2:7 (Pym 63, 7130). -/
def v0_51 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 63 ∧ verseTotal .Greek v0_51 = 7130 := ⟨rfl, rfl⟩

/-- Mark 2:8 (Pym 116, 14637). -/
def v0_52 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 116 ∧ verseTotal .Greek v0_52 = 14637 := ⟨rfl, rfl⟩

/-- Mark 2:9 (Pym 104, 10902). -/
def v0_53 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omega],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 104 ∧ verseTotal .Greek v0_53 = 10902 := ⟨rfl, rfl⟩

/-- Mark 2:10 (Pym 83, 10167). -/
def v0_54 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Upsilon, .Tau, .Iota, .Kappa, .Omega]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 83 ∧ verseTotal .Greek v0_54 = 10167 := ⟨rfl, rfl⟩

/-- Mark 2:11 (Pym 54, 5446). -/
def v0_55 : VerseOf .Greek := [
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 54 ∧ verseTotal .Greek v0_55 = 5446 := ⟨rfl, rfl⟩

/-- Mark 2:12 (Pym 124, 12234). -/
def v0_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 124 ∧ verseTotal .Greek v0_56 = 12234 := ⟨rfl, rfl⟩

/-- Mark 2:13 (Pym 75, 6808). -/
def v0_57 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 75 ∧ verseTotal .Greek v0_57 = 6808 := ⟨rfl, rfl⟩

/-- Mark 2:14 (Pym 104, 11345). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Phi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 104 ∧ verseTotal .Greek v0_58 = 11345 := ⟨rfl, rfl⟩

/-- Mark 2:15 (Pym 137, 14965). -/
def v0_59 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 137 ∧ verseTotal .Greek v0_59 = 14965 := ⟨rfl, rfl⟩

/-- Mark 2:16 (Pym 127, 19361). -/
def v0_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 127 ∧ verseTotal .Greek v0_60 = 19361 := ⟨rfl, rfl⟩

/-- Mark 2:17 (Pym 117, 14717). -/
def v0_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Alpha, .Tau, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 117 ∧ verseTotal .Greek v0_61 = 14717 := ⟨rfl, rfl⟩

/-- Mark 2:18 (Pym 157, 18239). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 157 ∧ verseTotal .Greek v0_62 = 18239 := ⟨rfl, rfl⟩

/-- Mark 2:19 (Pym 135, 20533). -/
def v0_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 135 ∧ verseTotal .Greek v0_63 = 20533 := ⟨rfl, rfl⟩

/-- Mark 2:20 (Pym 77, 8050). -/
def v0_64 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 77 ∧ verseTotal .Greek v0_64 = 8050 := ⟨rfl, rfl⟩

/-- Mark 2:21 (Pym 120, 11198). -/
def v0_65 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Eta, .Mu, .Alpha],
    [.Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Alpha, .Phi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Rho, .Alpha, .Pi, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 120 ∧ verseTotal .Greek v0_65 = 11198 := ⟨rfl, rfl⟩

/-- Mark 2:22 (Pym 125, 9886). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Rho, .Eta, .Xi, .Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 125 ∧ verseTotal .Greek v0_66 = 9886 := ⟨rfl, rfl⟩

/-- Mark 2:23 (Pym 111, 12294). -/
def v0_67 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Alpha, .SigmaFinal]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 111 ∧ verseTotal .Greek v0_67 = 12294 := ⟨rfl, rfl⟩

/-- Mark 2:24 (Pym 60, 6132). -/
def v0_68 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 60 ∧ verseTotal .Greek v0_68 = 6132 := ⟨rfl, rfl⟩

/-- Mark 2:25 (Pym 89, 9406). -/
def v0_69 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron, .Tau, .Epsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 89 ∧ verseTotal .Greek v0_69 = 9406 := ⟨rfl, rfl⟩

/-- Mark 2:26 (Pym 140, 18288). -/
def v0_70 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Alpha, .Beta, .Iota, .Alpha, .Theta, .Alpha, .Rho],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 140 ∧ verseTotal .Greek v0_70 = 18288 := ⟨rfl, rfl⟩

/-- Mark 2:27 (Pym 74, 7631). -/
def v0_71 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 74 ∧ verseTotal .Greek v0_71 = 7631 := ⟨rfl, rfl⟩

/-- Mark 2:28 (Pym 45, 7477). -/
def v0_72 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 45 ∧ verseTotal .Greek v0_72 = 7477 := ⟨rfl, rfl⟩

/-- Mark 3:1 (Pym 68, 6584). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 68 ∧ verseTotal .Greek v0_73 = 6584 := ⟨rfl, rfl⟩

/-- Mark 3:2 (Pym 68, 7665). -/
def v0_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 68 ∧ verseTotal .Greek v0_74 = 7665 := ⟨rfl, rfl⟩

/-- Mark 3:3 (Pym 54, 7530). -/
def v0_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Xi, .Eta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 54 ∧ verseTotal .Greek v0_75 = 7530 := ⟨rfl, rfl⟩

/-- Mark 3:4 (Pym 89, 9260). -/
def v0_76 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Iota, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 89 ∧ verseTotal .Greek v0_76 = 9260 := ⟨rfl, rfl⟩

/-- Mark 3:5 (Pym 138, 18147). -/
def v0_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Omega, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 138 ∧ verseTotal .Greek v0_77 = 18147 := ⟨rfl, rfl⟩

/-- Mark 3:6 (Pym 89, 12804). -/
def v0_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Nu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 89 ∧ verseTotal .Greek v0_78 = 12804 := ⟨rfl, rfl⟩

/-- Mark 3:7 (Pym 110, 12192). -/
def v0_79 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 110 ∧ verseTotal .Greek v0_79 = 12192 := ⟨rfl, rfl⟩

/-- Mark 3:8 (Pym 117, 11349). -/
def v0_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon, .Mu, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 117 ∧ verseTotal .Greek v0_80 = 11349 := ⟨rfl, rfl⟩

/-- Mark 3:9 (Pym 81, 8764). -/
def v0_81 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Theta, .Lambda, .Iota, .Beta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 81 ∧ verseTotal .Greek v0_81 = 8764 := ⟨rfl, rfl⟩

/-- Mark 3:10 (Pym 71, 10214). -/
def v0_82 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Psi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Alpha, .SigmaFinal]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 71 ∧ verseTotal .Greek v0_82 = 10214 := ⟨rfl, rfl⟩

/-- Mark 3:11 (Pym 91, 10912). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Iota, .Pi, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 91 ∧ verseTotal .Greek v0_83 = 10912 := ⟨rfl, rfl⟩

/-- Mark 3:12 (Pym 47, 4798). -/
def v0_84 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 47 ∧ verseTotal .Greek v0_84 = 4798 := ⟨rfl, rfl⟩

/-- Mark 3:13 (Pym 69, 5342). -/
def v0_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 69 ∧ verseTotal .Greek v0_85 = 5342 := ⟨rfl, rfl⟩

/-- Mark 3:14 (Pym 62, 7110). -/
def v0_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 62 ∧ verseTotal .Greek v0_86 = 7110 := ⟨rfl, rfl⟩

/-- Mark 3:15 (Pym 35, 2137). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 35 ∧ verseTotal .Greek v0_87 = 2137 := ⟨rfl, rfl⟩

/-- Mark 3:16 (Pym 51, 5522). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 51 ∧ verseTotal .Greek v0_88 = 5522 := ⟨rfl, rfl⟩

/-- Mark 3:17 (Pym 105, 10851). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Omicron, .Alpha, .Nu, .Eta, .Rho, .Gamma, .Epsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 105 ∧ verseTotal .Greek v0_89 = 10851 := ⟨rfl, rfl⟩

/-- Mark 3:18 (Pym 110, 7910). -/
def v0_90 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Theta, .Omicron, .Lambda, .Omicron, .Mu, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omega, .Mu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Phi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Delta, .Delta, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Nu, .Alpha, .Nu, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 110 ∧ verseTotal .Greek v0_90 = 7910 := ⟨rfl, rfl⟩

/-- Mark 3:19 (Pym 36, 3903). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Theta],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 36 ∧ verseTotal .Greek v0_91 = 3903 := ⟨rfl, rfl⟩

/-- Mark 3:20 (Pym 77, 8946). -/
def v0_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 77 ∧ verseTotal .Greek v0_92 = 8946 := ⟨rfl, rfl⟩

/-- Mark 3:21 (Pym 61, 5628). -/
def v0_93 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 61 ∧ verseTotal .Greek v0_93 = 5628 := ⟨rfl, rfl⟩

/-- Mark 3:22 (Pym 111, 10888). -/
def v0_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Epsilon, .Epsilon, .Lambda, .Zeta, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 111 ∧ verseTotal .Greek v0_94 = 10888 := ⟨rfl, rfl⟩

/-- Mark 3:23 (Pym 81, 7458). -/
def v0_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 81 ∧ verseTotal .Greek v0_95 = 7458 := ⟨rfl, rfl⟩

/-- Mark 3:24 (Pym 61, 4167). -/
def v0_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 61 ∧ verseTotal .Greek v0_96 = 4167 := ⟨rfl, rfl⟩

/-- Mark 3:25 (Pym 57, 4083). -/
def v0_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 57 ∧ verseTotal .Greek v0_97 = 4083 := ⟨rfl, rfl⟩

/-- Mark 3:26 (Pym 66, 6264). -/
def v0_98 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 66 ∧ verseTotal .Greek v0_98 = 6264 := ⟨rfl, rfl⟩

/-- Mark 3:27 (Pym 122, 14802). -/
def v0_99 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Rho, .Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Rho, .Pi, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 122 ∧ verseTotal .Greek v0_99 = 14802 := ⟨rfl, rfl⟩

/-- Mark 3:28 (Pym 96, 11911). -/
def v0_100 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 96 ∧ verseTotal .Greek v0_100 = 11911 := ⟨rfl, rfl⟩

/-- Mark 3:29 (Pym 90, 10384). -/
def v0_101 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 90 ∧ verseTotal .Greek v0_101 = 10384 := ⟨rfl, rfl⟩

/-- Mark 3:30 (Pym 28, 2291). -/
def v0_102 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 28 ∧ verseTotal .Greek v0_102 = 2291 := ⟨rfl, rfl⟩

/-- Mark 3:31 (Pym 87, 10603). -/
def v0_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega],
    [.Sigma, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 87 ∧ verseTotal .Greek v0_103 = 10603 := ⟨rfl, rfl⟩

/-- Mark 3:32 (Pym 80, 9864). -/
def v0_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omega],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 80 ∧ verseTotal .Greek v0_104 = 9864 := ⟨rfl, rfl⟩

/-- Mark 3:33 (Pym 54, 4837). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Eta],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 54 ∧ verseTotal .Greek v0_105 = 4837 := ⟨rfl, rfl⟩

/-- Mark 3:34 (Pym 77, 7675). -/
def v0_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 77 ∧ verseTotal .Greek v0_106 = 7675 := ⟨rfl, rfl⟩

/-- Mark 3:35 (Pym 65, 6509). -/
def v0_107 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 65 ∧ verseTotal .Greek v0_107 = 6509 := ⟨rfl, rfl⟩

/-- Mark 4:1 (Pym 156, 14059). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Mu, .Beta, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 156 ∧ verseTotal .Greek v0_108 = 14059 := ⟨rfl, rfl⟩

/-- Mark 4:2 (Pym 65, 5733). -/
def v0_109 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 65 ∧ verseTotal .Greek v0_109 = 5733 := ⟨rfl, rfl⟩

/-- Mark 4:3 (Pym 33, 3173). -/
def v0_110 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Iota]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 33 ∧ verseTotal .Greek v0_110 = 3173 := ⟨rfl, rfl⟩

/-- Mark 4:4 (Pym 76, 5900). -/
def v0_111 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 76 ∧ verseTotal .Greek v0_111 = 5900 := ⟨rfl, rfl⟩

/-- Mark 4:5 (Pym 86, 7737). -/
def v0_112 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega, .Delta, .Epsilon, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 86 ∧ verseTotal .Greek v0_112 = 7737 := ⟨rfl, rfl⟩

/-- Mark 4:6 (Pym 60, 3787). -/
def v0_113 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 60 ∧ verseTotal .Greek v0_113 = 3787 := ⟨rfl, rfl⟩

/-- Mark 4:7 (Pym 81, 5390). -/
def v0_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Nu, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 81 ∧ verseTotal .Greek v0_114 = 5390 := ⟨rfl, rfl⟩

/-- Mark 4:8 (Pym 113, 6364). -/
def v0_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 113 ∧ verseTotal .Greek v0_115 = 6364 := ⟨rfl, rfl⟩

/-- Mark 4:9 (Pym 32, 4272). -/
def v0_116 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 32 ∧ verseTotal .Greek v0_116 = 4272 := ⟨rfl, rfl⟩

/-- Mark 4:10 (Pym 69, 8552). -/
def v0_117 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 69 ∧ verseTotal .Greek v0_117 = 8552 := ⟨rfl, rfl⟩

/-- Mark 4:11 (Pym 99, 9259). -/
def v0_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 99 ∧ verseTotal .Greek v0_118 = 9259 := ⟨rfl, rfl⟩

/-- Mark 4:12 (Pym 94, 12028). -/
def v0_119 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 94 ∧ verseTotal .Greek v0_119 = 12028 := ⟨rfl, rfl⟩

/-- Mark 4:13 (Pym 72, 7555). -/
def v0_120 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 72 ∧ verseTotal .Greek v0_120 = 7555 := ⟨rfl, rfl⟩

/-- Mark 4:14 (Pym 23, 2368). -/
def v0_121 : VerseOf .Greek := [
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 23 ∧ verseTotal .Greek v0_121 = 2368 := ⟨rfl, rfl⟩

/-- Mark 4:15 (Pym 118, 12190). -/
def v0_122 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 118 ∧ verseTotal .Greek v0_122 = 12190 := ⟨rfl, rfl⟩

/-- Mark 4:16 (Pym 97, 11591). -/
def v0_123 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega, .Delta, .Eta],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 97 ∧ verseTotal .Greek v0_123 = 11591 := ⟨rfl, rfl⟩

/-- Mark 4:17 (Pym 104, 10325). -/
def v0_124 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 104 ∧ verseTotal .Greek v0_124 = 10325 := ⟨rfl, rfl⟩

/-- Mark 4:18 (Pym 69, 5260). -/
def v0_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 69 ∧ verseTotal .Greek v0_125 = 5260 := ⟨rfl, rfl⟩

/-- Mark 4:19 (Pym 117, 10126). -/
def v0_126 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Alpha],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Nu, .Iota, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 117 ∧ verseTotal .Greek v0_126 = 10126 := ⟨rfl, rfl⟩

/-- Mark 4:20 (Pym 133, 9981). -/
def v0_127 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 133 ∧ verseTotal .Greek v0_127 = 9981 := ⟨rfl, rfl⟩

/-- Mark 4:21 (Pym 88, 9637). -/
def v0_128 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Epsilon, .Theta, .Eta],
    [.Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Epsilon, .Theta, .Eta]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 88 ∧ verseTotal .Greek v0_128 = 9637 := ⟨rfl, rfl⟩

/-- Mark 4:22 (Pym 73, 7170). -/
def v0_129 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Upsilon, .Phi, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 73 ∧ verseTotal .Greek v0_129 = 7170 := ⟨rfl, rfl⟩

/-- Mark 4:23 (Pym 26, 4398). -/
def v0_130 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 26 ∧ verseTotal .Greek v0_130 = 4398 := ⟨rfl, rfl⟩

/-- Mark 4:24 (Pym 83, 8818). -/
def v0_131 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Mu, .Epsilon, .Tau, .Rho, .Omega],
    [.Mu, .Epsilon, .Tau, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 83 ∧ verseTotal .Greek v0_131 = 8818 := ⟨rfl, rfl⟩

/-- Mark 4:25 (Pym 58, 7120). -/
def v0_132 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 58 ∧ verseTotal .Greek v0_132 = 7120 := ⟨rfl, rfl⟩

/-- Mark 4:26 (Pym 67, 8140). -/
def v0_133 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 67 ∧ verseTotal .Greek v0_133 = 8140 := ⟨rfl, rfl⟩

/-- Mark 4:27 (Pym 79, 6780). -/
def v0_134 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Kappa, .Upsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 79 ∧ verseTotal .Greek v0_134 = 6780 := ⟨rfl, rfl⟩

/-- Mark 4:28 (Pym 68, 10590). -/
def v0_135 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Eta],
    [.Eta],
    [.Gamma, .Eta],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Iota]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 68 ∧ verseTotal .Greek v0_135 = 10590 := ⟨rfl, rfl⟩

/-- Mark 4:29 (Pym 67, 5565). -/
def v0_136 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 67 ∧ verseTotal .Greek v0_136 = 5565 := ⟨rfl, rfl⟩

/-- Mark 4:30 (Pym 66, 7603). -/
def v0_137 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta],
    [.Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 66 ∧ verseTotal .Greek v0_137 = 7603 := ⟨rfl, rfl⟩

/-- Mark 4:31 (Pym 77, 12026). -/
def v0_138 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omega],
    [.Sigma, .Iota, .Nu, .Alpha, .Pi, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Sigma, .Pi, .Alpha, .Rho, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 77 ∧ verseTotal .Greek v0_138 = 12026 := ⟨rfl, rfl⟩

/-- Mark 4:32 (Pym 134, 15279). -/
def v0_139 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Sigma, .Pi, .Alpha, .Rho, .Eta],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Chi, .Alpha, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 134 ∧ verseTotal .Greek v0_139 = 15279 := ⟨rfl, rfl⟩

/-- Mark 4:33 (Pym 69, 6413). -/
def v0_140 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 69 ∧ verseTotal .Greek v0_140 = 6413 := ⟨rfl, rfl⟩

/-- Mark 4:34 (Pym 71, 6628). -/
def v0_141 : VerseOf .Greek := [
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Upsilon, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 71 ∧ verseTotal .Greek v0_141 = 6628 := ⟨rfl, rfl⟩

/-- Mark 4:35 (Pym 62, 4866). -/
def v0_142 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 62 ∧ verseTotal .Greek v0_142 = 4866 := ⟨rfl, rfl⟩

/-- Mark 4:36 (Pym 73, 9250). -/
def v0_143 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 73 ∧ verseTotal .Greek v0_143 = 9250 := ⟨rfl, rfl⟩

/-- Mark 4:37 (Pym 84, 6327). -/
def v0_144 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Lambda, .Alpha, .Iota, .Lambda, .Alpha, .Psi],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Gamma, .Epsilon, .Mu, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 84 ∧ verseTotal .Greek v0_144 = 6327 := ⟨rfl, rfl⟩

/-- Mark 4:38 (Pym 111, 11158). -/
def v0_145 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Rho, .Upsilon, .Mu, .Nu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 111 ∧ verseTotal .Greek v0_145 = 11158 := ⟨rfl, rfl⟩

/-- Mark 4:39 (Pym 100, 8369). -/
def v0_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Sigma, .Iota, .Omega, .Pi, .Alpha],
    [.Pi, .Epsilon, .Phi, .Iota, .Mu, .Omega, .Sigma, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 100 ∧ verseTotal .Greek v0_146 = 8369 := ⟨rfl, rfl⟩

/-- Mark 4:40 (Pym 41, 5026). -/
def v0_147 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Epsilon, .Iota, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 41 ∧ verseTotal .Greek v0_147 = 5026 := ⟨rfl, rfl⟩

/-- Mark 4:41 (Pym 96, 9120). -/
def v0_148 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 96 ∧ verseTotal .Greek v0_148 = 9120 := ⟨rfl, rfl⟩

/-- Mark 5:1 (Pym 52, 6667). -/
def v0_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Rho, .Alpha, .Sigma, .Eta, .Nu, .Omega, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 52 ∧ verseTotal .Greek v0_149 = 6667 := ⟨rfl, rfl⟩

/-- Mark 5:2 (Pym 86, 12733). -/
def v0_150 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 86 ∧ verseTotal .Greek v0_150 = 12733 := ⟨rfl, rfl⟩

/-- Mark 5:3 (Pym 76, 7545). -/
def v0_151 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 76 ∧ verseTotal .Greek v0_151 = 7545 := ⟨rfl, rfl⟩

/-- Mark 5:4 (Pym 122, 12381). -/
def v0_152 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Delta, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Sigma, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Delta, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Tau, .Rho, .Iota, .Phi, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Alpha, .Iota]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 122 ∧ verseTotal .Greek v0_152 = 12381 := ⟨rfl, rfl⟩

/-- Mark 5:5 (Pym 89, 8171). -/
def v0_153 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Nu],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Omicron, .Pi, .Tau, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 89 ∧ verseTotal .Greek v0_153 = 8171 := ⟨rfl, rfl⟩

/-- Mark 5:6 (Pym 54, 4744). -/
def v0_154 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Delta, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 54 ∧ verseTotal .Greek v0_154 = 4744 := ⟨rfl, rfl⟩

/-- Mark 5:7 (Pym 89, 10395). -/
def v0_155 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Kappa, .Iota, .Zeta, .Omega],
    [.Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 89 ∧ verseTotal .Greek v0_155 = 10395 := ⟨rfl, rfl⟩

/-- Mark 5:8 (Pym 51, 5990). -/
def v0_156 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 51 ∧ verseTotal .Greek v0_156 = 5990 := ⟨rfl, rfl⟩

/-- Mark 5:9 (Pym 65, 6771). -/
def v0_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Iota, .Omega, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 65 ∧ verseTotal .Greek v0_157 = 6771 := ⟨rfl, rfl⟩

/-- Mark 5:10 (Pym 51, 5904). -/
def v0_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Eta],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 51 ∧ verseTotal .Greek v0_158 = 5904 := ⟨rfl, rfl⟩

/-- Mark 5:11 (Pym 44, 4071). -/
def v0_159 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 44 ∧ verseTotal .Greek v0_159 = 4071 := ⟨rfl, rfl⟩

/-- Mark 5:12 (Pym 73, 8638). -/
def v0_160 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Omicron, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 73 ∧ verseTotal .Greek v0_160 = 8638 := ⟨rfl, rfl⟩

/-- Mark 5:13 (Pym 150, 15311). -/
def v0_161 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Omicron, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Eta, .Mu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Nu, .Iota, .Gamma, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 150 ∧ verseTotal .Greek v0_161 = 15311 := ⟨rfl, rfl⟩

/-- Mark 5:14 (Pym 95, 8375). -/
def v0_162 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 95 ∧ verseTotal .Greek v0_162 = 8375 := ⟨rfl, rfl⟩

/-- Mark 5:15 (Pym 121, 12775). -/
def v0_163 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Eta, .Kappa, .Omicron, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 121 ∧ verseTotal .Greek v0_163 = 12775 := ⟨rfl, rfl⟩

/-- Mark 5:16 (Pym 69, 9166). -/
def v0_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 69 ∧ verseTotal .Greek v0_164 = 9166 := ⟨rfl, rfl⟩

/-- Mark 5:17 (Pym 49, 5811). -/
def v0_165 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 49 ∧ verseTotal .Greek v0_165 = 5811 := ⟨rfl, rfl⟩

/-- Mark 5:18 (Pym 69, 6232). -/
def v0_166 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 69 ∧ verseTotal .Greek v0_166 = 6232 := ⟨rfl, rfl⟩

/-- Mark 5:19 (Pym 114, 11402). -/
def v0_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Sigma, .Alpha],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Epsilon, .Eta, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 114 ∧ verseTotal .Greek v0_167 = 11402 := ⟨rfl, rfl⟩

/-- Mark 5:20 (Pym 81, 6773). -/
def v0_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 81 ∧ verseTotal .Greek v0_168 = 6773 := ⟨rfl, rfl⟩

/-- Mark 5:21 (Pym 92, 10700). -/
def v0_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Pi, .Epsilon, .Rho, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 92 ∧ verseTotal .Greek v0_169 = 10700 := ⟨rfl, rfl⟩

/-- Mark 5:22 (Pym 78, 11514). -/
def v0_170 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omega, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 78 ∧ verseTotal .Greek v0_170 = 11514 := ⟨rfl, rfl⟩

/-- Mark 5:23 (Pym 96, 11853). -/
def v0_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Sigma, .Eta]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 96 ∧ verseTotal .Greek v0_171 = 11853 := ⟨rfl, rfl⟩

/-- Mark 5:24 (Pym 62, 7312). -/
def v0_172 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Theta, .Lambda, .Iota, .Beta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 62 ∧ verseTotal .Greek v0_172 = 7312 := ⟨rfl, rfl⟩

/-- Mark 5:25 (Pym 34, 3702). -/
def v0_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Tau, .Eta]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 34 ∧ verseTotal .Greek v0_173 = 3702 := ⟨rfl, rfl⟩

/-- Mark 5:26 (Pym 104, 10398). -/
def v0_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Iota, .Alpha, .Tau, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 104 ∧ verseTotal .Greek v0_174 = 10398 := ⟨rfl, rfl⟩

/-- Mark 5:27 (Pym 62, 10191). -/
def v0_175 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 62 ∧ verseTotal .Greek v0_175 = 10191 := ⟨rfl, rfl⟩

/-- Mark 5:28 (Pym 48, 7131). -/
def v0_176 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Psi, .Omega, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 48 ∧ verseTotal .Greek v0_176 = 7131 := ⟨rfl, rfl⟩

/-- Mark 5:29 (Pym 73, 9219). -/
def v0_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Eta],
    [.Pi, .Eta, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omicron, .SigmaFinal]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 73 ∧ verseTotal .Greek v0_177 = 9219 := ⟨rfl, rfl⟩

/-- Mark 5:30 (Pym 103, 15985). -/
def v0_178 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 103 ∧ verseTotal .Greek v0_178 = 15985 := ⟨rfl, rfl⟩

/-- Mark 5:31 (Pym 75, 8597). -/
def v0_179 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Theta, .Lambda, .Iota, .Beta, .Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 75 ∧ verseTotal .Greek v0_179 = 8597 := ⟨rfl, rfl⟩

/-- Mark 5:32 (Pym 37, 2920). -/
def v0_180 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Omicron],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Sigma, .Alpha, .Nu]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 37 ∧ verseTotal .Greek v0_180 = 2920 := ⟨rfl, rfl⟩

/-- Mark 5:33 (Pym 95, 8740). -/
def v0_181 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Delta, .Upsilon, .Iota, .Alpha],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 95 ∧ verseTotal .Greek v0_181 = 8740 := ⟨rfl, rfl⟩

/-- Mark 5:34 (Pym 82, 8691). -/
def v0_182 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Theta, .Iota],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 82 ∧ verseTotal .Greek v0_182 = 8691 := ⟨rfl, rfl⟩

/-- Mark 5:35 (Pym 100, 12405). -/
def v0_183 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Sigma, .Kappa, .Upsilon, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 100 ∧ verseTotal .Greek v0_183 = 12405 := ⟨rfl, rfl⟩

/-- Mark 5:36 (Pym 75, 9920). -/
def v0_184 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omega],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 75 ∧ verseTotal .Greek v0_184 = 9920 := ⟨rfl, rfl⟩

/-- Mark 5:37 (Pym 90, 10075). -/
def v0_185 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 90 ∧ verseTotal .Greek v0_185 = 10075 := ⟨rfl, rfl⟩

/-- Mark 5:38 (Pym 85, 8737). -/
def v0_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 85 ∧ verseTotal .Greek v0_186 = 8737 := ⟨rfl, rfl⟩

/-- Mark 5:39 (Pym 76, 5498). -/
def v0_187 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 76 ∧ verseTotal .Greek v0_187 = 5498 := ⟨rfl, rfl⟩

/-- Mark 5:40 (Pym 125, 13359). -/
def v0_188 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 125 ∧ verseTotal .Greek v0_188 = 13359 := ⟨rfl, rfl⟩

/-- Mark 5:41 (Pym 94, 9061). -/
def v0_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Alpha, .Lambda, .Iota, .Theta, .Alpha],
    [.Kappa, .Omicron, .Upsilon, .Mu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 94 ∧ verseTotal .Greek v0_189 = 9061 := ⟨rfl, rfl⟩

/-- Mark 5:42 (Pym 83, 7980). -/
def v0_190 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Tau, .Omicron],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 83 ∧ verseTotal .Greek v0_190 = 7980 := ⟨rfl, rfl⟩

/-- Mark 5:43 (Pym 68, 5370). -/
def v0_191 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 68 ∧ verseTotal .Greek v0_191 = 5370 := ⟨rfl, rfl⟩

/-- Mark 6:1 (Pym 78, 8076). -/
def v0_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 78 ∧ verseTotal .Greek v0_192 = 8076 := ⟨rfl, rfl⟩

/-- Mark 6:2 (Pym 174, 20206). -/
def v0_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Eta],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 174 ∧ verseTotal .Greek v0_193 = 20206 := ⟨rfl, rfl⟩

/-- Mark 6:3 (Pym 138, 17952). -/
def v0_194 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 138 ∧ verseTotal .Greek v0_194 = 17952 := ⟨rfl, rfl⟩

/-- Mark 6:4 (Pym 109, 12331). -/
def v0_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 109 ∧ verseTotal .Greek v0_195 = 12331 := ⟨rfl, rfl⟩

/-- Mark 6:5 (Pym 86, 7738). -/
def v0_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Rho, .Omega, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 86 ∧ verseTotal .Greek v0_196 = 7738 := ⟨rfl, rfl⟩

/-- Mark 6:6 (Pym 63, 7338). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Gamma, .Epsilon, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 63 ∧ verseTotal .Greek v0_197 = 7338 := ⟨rfl, rfl⟩

/-- Mark 6:7 (Pym 104, 13941). -/
def v0_198 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega, .Nu]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 104 ∧ verseTotal .Greek v0_198 = 13941 := ⟨rfl, rfl⟩

/-- Mark 6:8 (Pym 90, 6788). -/
def v0_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Iota, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Nu, .Eta, .Nu],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Nu]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 90 ∧ verseTotal .Greek v0_199 = 6788 := ⟨rfl, rfl⟩

/-- Mark 6:9 (Pym 49, 5087). -/
def v0_200 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 49 ∧ verseTotal .Greek v0_200 = 5087 := ⟨rfl, rfl⟩

/-- Mark 6:10 (Pym 70, 4761). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 70 ∧ verseTotal .Greek v0_201 = 4761 := ⟨rfl, rfl⟩

/-- Mark 6:11 (Pym 119, 16370). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Tau, .Iota, .Nu, .Alpha, .Xi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 119 ∧ verseTotal .Greek v0_202 = 16370 := ⟨rfl, rfl⟩

/-- Mark 6:12 (Pym 34, 2996). -/
def v0_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 34 ∧ verseTotal .Greek v0_203 = 2996 := ⟨rfl, rfl⟩

/-- Mark 6:13 (Pym 69, 6038). -/
def v0_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Epsilon, .Iota, .Phi, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Rho, .Omega, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omicron, .Nu]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 69 ∧ verseTotal .Greek v0_204 = 6038 := ⟨rfl, rfl⟩

/-- Mark 6:14 (Pym 136, 14766). -/
def v0_205 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 136 ∧ verseTotal .Greek v0_205 = 14766 := ⟨rfl, rfl⟩

/-- Mark 6:15 (Pym 66, 7739). -/
def v0_206 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 66 ∧ verseTotal .Greek v0_206 = 7739 := ⟨rfl, rfl⟩

/-- Mark 6:16 (Pym 56, 6112). -/
def v0_207 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Alpha],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 56 ∧ verseTotal .Greek v0_207 = 6112 := ⟨rfl, rfl⟩

/-- Mark 6:17 (Pym 126, 14746). -/
def v0_208 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Gamma, .Alpha, .Mu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 126 ∧ verseTotal .Greek v0_208 = 14746 := ⟨rfl, rfl⟩

/-- Mark 6:18 (Pym 68, 9154). -/
def v0_209 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Eta, .Rho, .Omega, .Delta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 68 ∧ verseTotal .Greek v0_209 = 9154 := ⟨rfl, rfl⟩

/-- Mark 6:19 (Pym 58, 6226). -/
def v0_210 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 58 ∧ verseTotal .Greek v0_210 = 6226 := ⟨rfl, rfl⟩

/-- Mark 6:20 (Pym 120, 13251). -/
def v0_211 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Beta, .Epsilon, .Iota, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Eta, .Pi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Epsilon, .Nu]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 120 ∧ verseTotal .Greek v0_211 = 13251 := ⟨rfl, rfl⟩

/-- Mark 6:21 (Pym 130, 14095). -/
def v0_212 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 130 ∧ verseTotal .Greek v0_212 = 14095 := ⟨rfl, rfl⟩

/-- Mark 6:22 (Pym 147, 17721). -/
def v0_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Chi, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Eta, .Rho, .Omega, .Delta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omega],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 147 ∧ verseTotal .Greek v0_213 = 17721 := ⟨rfl, rfl⟩

/-- Mark 6:23 (Pym 60, 8607). -/
def v0_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 60 ∧ verseTotal .Greek v0_214 = 8607 := ⟨rfl, rfl⟩

/-- Mark 6:24 (Pym 79, 8696). -/
def v0_215 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omega, .Mu, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 79 ∧ verseTotal .Greek v0_215 = 8696 := ⟨rfl, rfl⟩

/-- Mark 6:25 (Pym 115, 13753). -/
def v0_216 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 115 ∧ verseTotal .Greek v0_216 = 13753 := ⟨rfl, rfl⟩

/-- Mark 6:26 (Pym 86, 8213). -/
def v0_217 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 86 ∧ verseTotal .Greek v0_217 = 8213 := ⟨rfl, rfl⟩

/-- Mark 6:27 (Pym 106, 10936). -/
def v0_218 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Sigma, .Pi, .Epsilon, .Kappa, .Omicron, .Upsilon, .Lambda, .Alpha, .Tau, .Omicron, .Rho, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 106 ∧ verseTotal .Greek v0_218 = 10936 := ⟨rfl, rfl⟩

/-- Mark 6:28 (Pym 93, 10796). -/
def v0_219 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 93 ∧ verseTotal .Greek v0_219 = 10796 := ⟨rfl, rfl⟩

/-- Mark 6:29 (Pym 73, 7920). -/
def v0_220 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 73 ∧ verseTotal .Greek v0_220 = 7920 := ⟨rfl, rfl⟩

/-- Mark 6:30 (Pym 84, 6922). -/
def v0_221 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha, .Nu]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 84 ∧ verseTotal .Greek v0_221 = 6922 := ⟨rfl, rfl⟩

/-- Mark 6:31 (Pym 131, 10919). -/
def v0_222 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 131 ∧ verseTotal .Greek v0_222 = 10919 := ⟨rfl, rfl⟩

/-- Mark 6:32 (Pym 41, 3878). -/
def v0_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 41 ∧ verseTotal .Greek v0_223 = 3878 := ⟨rfl, rfl⟩

/-- Mark 6:33 (Pym 96, 10538). -/
def v0_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Zeta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 96 ∧ verseTotal .Greek v0_224 = 10538 := ⟨rfl, rfl⟩

/-- Mark 6:34 (Pym 108, 11176). -/
def v0_225 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 108 ∧ verseTotal .Greek v0_225 = 11176 := ⟨rfl, rfl⟩

/-- Mark 6:35 (Pym 95, 9732). -/
def v0_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Eta],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 95 ∧ verseTotal .Greek v0_226 = 9732 := ⟨rfl, rfl⟩

/-- Mark 6:36 (Pym 79, 11699). -/
def v0_227 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 79 ∧ verseTotal .Greek v0_227 = 11699 := ⟨rfl, rfl⟩

/-- Mark 6:37 (Pym 125, 14628). -/
def v0_228 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 125 ∧ verseTotal .Greek v0_228 = 14628 := ⟨rfl, rfl⟩

/-- Mark 6:38 (Pym 78, 8879). -/
def v0_229 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 78 ∧ verseTotal .Greek v0_229 = 8879 := ⟨rfl, rfl⟩

/-- Mark 6:39 (Pym 63, 9720). -/
def v0_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Lambda, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Pi, .Omicron, .Sigma, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Pi, .Omicron, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Chi, .Lambda, .Omega, .Rho, .Omega],
    [.Chi, .Omicron, .Rho, .Tau, .Omega]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 63 ∧ verseTotal .Greek v0_230 = 9720 := ⟨rfl, rfl⟩

/-- Mark 6:40 (Pym 52, 3232). -/
def v0_231 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Alpha, .Sigma, .Iota, .Alpha, .Iota],
    [.Pi, .Rho, .Alpha, .Sigma, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 52 ∧ verseTotal .Greek v0_231 = 3232 := ⟨rfl, rfl⟩

/-- Mark 6:41 (Pym 168, 20829). -/
def v0_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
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
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 168 ∧ verseTotal .Greek v0_232 = 20829 := ⟨rfl, rfl⟩

/-- Mark 6:42 (Pym 30, 2871). -/
def v0_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 30 ∧ verseTotal .Greek v0_233 = 2871 := ⟨rfl, rfl⟩

/-- Mark 6:43 (Pym 52, 7678). -/
def v0_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 52 ∧ verseTotal .Greek v0_234 = 7678 := ⟨rfl, rfl⟩

/-- Mark 6:44 (Pym 47, 5296). -/
def v0_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 47 ∧ verseTotal .Greek v0_235 = 5296 := ⟨rfl, rfl⟩

/-- Mark 6:45 (Pym 108, 10812). -/
def v0_236 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 108 ∧ verseTotal .Greek v0_236 = 10812 := ⟨rfl, rfl⟩

/-- Mark 6:46 (Pym 49, 4234). -/
def v0_237 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 49 ∧ verseTotal .Greek v0_237 = 4234 := ⟨rfl, rfl⟩

/-- Mark 6:47 (Pym 66, 6684). -/
def v0_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 66 ∧ verseTotal .Greek v0_238 = 6684 := ⟨rfl, rfl⟩

/-- Mark 6:48 (Pym 157, 18478). -/
def v0_239 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Upsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 157 ∧ verseTotal .Greek v0_239 = 18478 := ⟨rfl, rfl⟩

/-- Mark 6:49 (Pym 76, 6745). -/
def v0_240 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Alpha, .Nu, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 76 ∧ verseTotal .Greek v0_240 = 6745 := ⟨rfl, rfl⟩

/-- Mark 6:50 (Pym 96, 9741). -/
def v0_241 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 96 ∧ verseTotal .Greek v0_241 = 9741 := ⟨rfl, rfl⟩

/-- Mark 6:51 (Pym 82, 6960). -/
def v0_242 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 82 ∧ verseTotal .Greek v0_242 = 6960 := ⟨rfl, rfl⟩

/-- Mark 6:52 (Pym 52, 6441). -/
def v0_243 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Pi, .Epsilon, .Pi, .Omega, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 52 ∧ verseTotal .Greek v0_243 = 6441 := ⟨rfl, rfl⟩

/-- Mark 6:53 (Pym 60, 4505). -/
def v0_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Pi, .Epsilon, .Rho, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .Rho, .Epsilon, .Tau],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Rho, .Mu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 60 ∧ verseTotal .Greek v0_244 = 4505 := ⟨rfl, rfl⟩

/-- Mark 6:54 (Pym 49, 7024). -/
def v0_245 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 49 ∧ verseTotal .Greek v0_245 = 7024 := ⟨rfl, rfl⟩

/-- Mark 6:55 (Pym 101, 11264). -/
def v0_246 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 101 ∧ verseTotal .Greek v0_246 = 11264 := ⟨rfl, rfl⟩

/-- Mark 6:56 (Pym 171, 20889). -/
def v0_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Sigma, .Pi, .Epsilon, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Psi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Alpha, .Nu],
    [.Eta, .Psi, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Omega, .Zeta, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 171 ∧ verseTotal .Greek v0_247 = 20889 := ⟨rfl, rfl⟩

/-- Mark 7:1 (Pym 76, 9050). -/
def v0_248 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 76 ∧ verseTotal .Greek v0_248 = 9050 := ⟨rfl, rfl⟩

/-- Mark 7:2 (Pym 82, 11817). -/
def v0_249 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Iota, .Pi, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 82 ∧ verseTotal .Greek v0_249 = 11817 := ⟨rfl, rfl⟩

/-- Mark 7:3 (Pym 108, 13337). -/
def v0_250 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Upsilon, .Gamma, .Mu, .Eta],
    [.Nu, .Iota, .Psi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 108 ∧ verseTotal .Greek v0_250 = 13337 := ⟨rfl, rfl⟩

/-- Mark 7:4 (Pym 119, 12184). -/
def v0_251 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Epsilon, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Kappa, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Omega, .Nu]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 119 ∧ verseTotal .Greek v0_251 = 12184 := ⟨rfl, rfl⟩

/-- Mark 7:5 (Pym 139, 15886). -/
def v0_252 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 139 ∧ verseTotal .Greek v0_252 = 15886 := ⟨rfl, rfl⟩

/-- Mark 7:6 (Pym 130, 18200). -/
def v0_253 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Rho, .Omega],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 130 ∧ verseTotal .Greek v0_253 = 18200 := ⟨rfl, rfl⟩

/-- Mark 7:7 (Pym 56, 5054). -/
def v0_254 : VerseOf .Greek := [
    [.Mu, .Alpha, .Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Alpha, .Lambda, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 56 ∧ verseTotal .Greek v0_254 = 5054 := ⟨rfl, rfl⟩

/-- Mark 7:8 (Pym 55, 7841). -/
def v0_255 : VerseOf .Greek := [
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 55 ∧ verseTotal .Greek v0_255 = 7841 := ⟨rfl, rfl⟩

/-- Mark 7:9 (Pym 72, 8075). -/
def v0_256 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Alpha, .Theta, .Epsilon, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 72 ∧ verseTotal .Greek v0_256 = 8075 := ⟨rfl, rfl⟩

/-- Mark 7:10 (Pym 86, 10759). -/
def v0_257 : VerseOf .Greek := [
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Alpha, .Tau, .Omega]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 86 ∧ verseTotal .Greek v0_257 = 10759 := ⟨rfl, rfl⟩

/-- Mark 7:11 (Pym 78, 9014). -/
def v0_258 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Kappa, .Omicron, .Rho, .Beta, .Alpha, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 78 ∧ verseTotal .Greek v0_258 = 9014 := ⟨rfl, rfl⟩

/-- Mark 7:12 (Pym 44, 5720). -/
def v0_259 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 44 ∧ verseTotal .Greek v0_259 = 5720 := ⟨rfl, rfl⟩

/-- Mark 7:13 (Pym 81, 9012). -/
def v0_260 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 81 ∧ verseTotal .Greek v0_260 = 9012 := ⟨rfl, rfl⟩

/-- Mark 7:14 (Pym 69, 6727). -/
def v0_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 69 ∧ verseTotal .Greek v0_261 = 6727 := ⟨rfl, rfl⟩

/-- Mark 7:15 (Pym 128, 16243). -/
def v0_262 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 128 ∧ verseTotal .Greek v0_262 = 16243 := ⟨rfl, rfl⟩

/-- Mark 7:17 (Pym 72, 8533). -/
def v0_263 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 72 ∧ verseTotal .Greek v0_263 = 8533 := ⟨rfl, rfl⟩

/-- Mark 7:18 (Pym 111, 13955). -/
def v0_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 111 ∧ verseTotal .Greek v0_264 = 13955 := ⟨rfl, rfl⟩

/-- Mark 7:19 (Pym 103, 10909). -/
def v0_265 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Phi, .Epsilon, .Delta, .Rho, .Omega, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 103 ∧ verseTotal .Greek v0_265 = 10909 := ⟨rfl, rfl⟩

/-- Mark 7:20 (Pym 62, 6097). -/
def v0_266 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 62 ∧ verseTotal .Greek v0_266 = 6097 := ⟨rfl, rfl⟩

/-- Mark 7:21 (Pym 83, 8159). -/
def v0_267 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .Iota],
    [.Kappa, .Lambda, .Omicron, .Pi, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Iota]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 83 ∧ verseTotal .Greek v0_267 = 8159 := ⟨rfl, rfl⟩

/-- Mark 7:22 (Pym 81, 6799). -/
def v0_268 : VerseOf .Greek := [
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha, .Iota],
    [.Delta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Iota, .Alpha],
    [.Alpha, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 81 ∧ verseTotal .Greek v0_268 = 6799 := ⟨rfl, rfl⟩

/-- Mark 7:23 (Pym 55, 5950). -/
def v0_269 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 55 ∧ verseTotal .Greek v0_269 = 5950 := ⟨rfl, rfl⟩

/-- Mark 7:24 (Pym 94, 7196). -/
def v0_270 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Iota, .Alpha],
    [.Tau, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta],
    [.Lambda, .Alpha, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 94 ∧ verseTotal .Greek v0_270 = 7196 := ⟨rfl, rfl⟩

/-- Mark 7:25 (Pym 102, 12479). -/
def v0_271 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 102 ∧ verseTotal .Greek v0_271 = 12479 := ⟨rfl, rfl⟩

/-- Mark 7:26 (Pym 88, 9271). -/
def v0_272 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Omicron, .Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Iota, .Sigma, .Sigma, .Alpha],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 88 ∧ verseTotal .Greek v0_272 = 9271 := ⟨rfl, rfl⟩

/-- Mark 7:27 (Pym 101, 11264). -/
def v0_273 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 101 ∧ verseTotal .Greek v0_273 = 11264 := ⟨rfl, rfl⟩

/-- Mark 7:28 (Pym 89, 12694). -/
def v0_274 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Upsilon, .Nu, .Alpha, .Rho, .Iota, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Psi, .Iota, .Chi, .Iota, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omega, .Nu]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 89 ∧ verseTotal .Greek v0_274 = 12694 := ⟨rfl, rfl⟩

/-- Mark 7:29 (Pym 71, 6790). -/
def v0_275 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 71 ∧ verseTotal .Greek v0_275 = 6790 := ⟨rfl, rfl⟩

/-- Mark 7:30 (Pym 88, 6152). -/
def v0_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .SigmaFinal]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 88 ∧ verseTotal .Greek v0_276 = 6152 := ⟨rfl, rfl⟩

/-- Mark 7:31 (Pym 97, 11758). -/
def v0_277 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 97 ∧ verseTotal .Greek v0_277 = 11758 := ⟨rfl, rfl⟩

/-- Mark 7:32 (Pym 72, 9205). -/
def v0_278 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Omega, .Phi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Gamma, .Iota, .Lambda, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 72 ∧ verseTotal .Greek v0_278 = 9205 := ⟨rfl, rfl⟩

/-- Mark 7:33 (Pym 105, 15816). -/
def v0_279 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 105 ∧ verseTotal .Greek v0_279 = 15816 := ⟨rfl, rfl⟩

/-- Mark 7:34 (Pym 69, 7381). -/
def v0_280 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Phi, .Phi, .Alpha, .Theta, .Alpha],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Chi, .Theta, .Eta, .Tau, .Iota]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 69 ∧ verseTotal .Greek v0_280 = 7381 := ⟨rfl, rfl⟩

/-- Mark 7:35 (Pym 68, 7198). -/
def v0_281 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Gamma, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Theta, .Eta],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Rho, .Theta, .Omega, .SigmaFinal]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 68 ∧ verseTotal .Greek v0_281 = 7198 := ⟨rfl, rfl⟩

/-- Mark 7:36 (Pym 91, 8807). -/
def v0_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 91 ∧ verseTotal .Greek v0_282 = 8807 := ⟨rfl, rfl⟩

/-- Mark 7:37 (Pym 95, 10374). -/
def v0_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omega, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 95 ∧ verseTotal .Greek v0_283 = 10374 := ⟨rfl, rfl⟩

/-- Mark 8:1 (Pym 100, 11405). -/
def v0_284 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 100 ∧ verseTotal .Greek v0_284 = 11405 := ⟨rfl, rfl⟩

/-- Mark 8:2 (Pym 78, 8741). -/
def v0_285 : VerseOf .Greek := [
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 78 ∧ verseTotal .Greek v0_285 = 8741 := ⟨rfl, rfl⟩

/-- Mark 8:3 (Pym 88, 11020). -/
def v0_286 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 88 ∧ verseTotal .Greek v0_286 = 11020 := ⟨rfl, rfl⟩

/-- Mark 8:4 (Pym 84, 11249). -/
def v0_287 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Rho, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 84 ∧ verseTotal .Greek v0_287 = 11249 := ⟨rfl, rfl⟩

/-- Mark 8:5 (Pym 44, 6238). -/
def v0_288 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 44 ∧ verseTotal .Greek v0_288 = 6238 := ⟨rfl, rfl⟩

/-- Mark 8:6 (Pym 137, 17163). -/
def v0_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 137 ∧ verseTotal .Greek v0_289 = 17163 := ⟨rfl, rfl⟩

/-- Mark 8:7 (Pym 60, 5314). -/
def v0_290 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Delta, .Iota, .Alpha],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 60 ∧ verseTotal .Greek v0_290 = 5314 := ⟨rfl, rfl⟩

/-- Mark 8:8 (Pym 64, 6590). -/
def v0_291 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Pi, .Upsilon, .Rho, .Iota, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 64 ∧ verseTotal .Greek v0_291 = 6590 := ⟨rfl, rfl⟩

/-- Mark 8:9 (Pym 39, 5107). -/
def v0_292 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 39 ∧ verseTotal .Greek v0_292 = 5107 := ⟨rfl, rfl⟩

/-- Mark 8:10 (Pym 67, 7440). -/
def v0_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Delta, .Alpha, .Lambda, .Mu, .Alpha, .Nu, .Omicron, .Upsilon, .Theta, .Alpha]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 67 ∧ verseTotal .Greek v0_293 = 7440 := ⟨rfl, rfl⟩

/-- Mark 8:11 (Pym 96, 11082). -/
def v0_294 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 96 ∧ verseTotal .Greek v0_294 = 11082 := ⟨rfl, rfl⟩

/-- Mark 8:12 (Pym 100, 9737). -/
def v0_295 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 100 ∧ verseTotal .Greek v0_295 = 9737 := ⟨rfl, rfl⟩

/-- Mark 8:13 (Pym 41, 3541). -/
def v0_296 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Mu, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 41 ∧ verseTotal .Greek v0_296 = 3541 := ⟨rfl, rfl⟩

/-- Mark 8:14 (Pym 66, 7471). -/
def v0_297 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Theta, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu, .Alpha],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 66 ∧ verseTotal .Greek v0_297 = 7471 := ⟨rfl, rfl⟩

/-- Mark 8:15 (Pym 77, 10474). -/
def v0_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 77 ∧ verseTotal .Greek v0_298 = 10474 := ⟨rfl, rfl⟩

/-- Mark 8:16 (Pym 46, 5155). -/
def v0_299 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 46 ∧ verseTotal .Greek v0_299 = 5155 := ⟨rfl, rfl⟩

/-- Mark 8:17 (Pym 101, 13314). -/
def v0_300 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Pi, .Omega, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 101 ∧ verseTotal .Greek v0_300 = 13314 := ⟨rfl, rfl⟩

/-- Mark 8:18 (Pym 64, 8574). -/
def v0_301 : VerseOf .Greek := [
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 64 ∧ verseTotal .Greek v0_301 = 8574 := ⟨rfl, rfl⟩

/-- Mark 8:19 (Pym 99, 14016). -/
def v0_302 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Rho, .Alpha, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 99 ∧ verseTotal .Greek v0_302 = 14016 := ⟨rfl, rfl⟩

/-- Mark 8:20 (Pym 91, 13949). -/
def v0_303 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omega, .Nu],
    [.Sigma, .Pi, .Upsilon, .Rho, .Iota, .Delta, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Eta, .Rho, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 91 ∧ verseTotal .Greek v0_303 = 13949 := ⟨rfl, rfl⟩

/-- Mark 8:21 (Pym 26, 3430). -/
def v0_304 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 26 ∧ verseTotal .Greek v0_304 = 3430 := ⟨rfl, rfl⟩

/-- Mark 8:22 (Pym 78, 9951). -/
def v0_305 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Psi, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 78 ∧ verseTotal .Greek v0_305 = 9951 := ⟨rfl, rfl⟩

/-- Mark 8:23 (Pym 126, 17385). -/
def v0_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 126 ∧ verseTotal .Greek v0_306 = 17385 := ⟨rfl, rfl⟩

/-- Mark 8:24 (Pym 63, 8827). -/
def v0_307 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Alpha],
    [.Omicron, .Rho, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 63 ∧ verseTotal .Greek v0_307 = 8827 := ⟨rfl, rfl⟩

/-- Mark 8:25 (Pym 98, 9873). -/
def v0_308 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta, .Lambda, .Alpha, .Upsilon, .Gamma, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 98 ∧ verseTotal .Greek v0_308 = 9873 := ⟨rfl, rfl⟩

/-- Mark 8:26 (Pym 59, 6047). -/
def v0_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 59 ∧ verseTotal .Greek v0_309 = 6047 := ⟨rfl, rfl⟩

/-- Mark 8:27 (Pym 139, 16401). -/
def v0_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 139 ∧ verseTotal .Greek v0_310 = 16401 := ⟨rfl, rfl⟩

/-- Mark 8:28 (Pym 80, 9193). -/
def v0_311 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 80 ∧ verseTotal .Greek v0_311 = 9193 := ⟨rfl, rfl⟩

/-- Mark 8:29 (Pym 83, 10210). -/
def v0_312 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 83 ∧ verseTotal .Greek v0_312 = 10210 := ⟨rfl, rfl⟩

/-- Mark 8:30 (Pym 44, 4357). -/
def v0_313 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 44 ∧ verseTotal .Greek v0_313 = 4357 := ⟨rfl, rfl⟩

/-- Mark 8:31 (Pym 167, 18558). -/
def v0_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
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
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 167 ∧ verseTotal .Greek v0_314 = 18558 := ⟨rfl, rfl⟩

/-- Mark 8:32 (Pym 71, 6386). -/
def v0_315 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 71 ∧ verseTotal .Greek v0_315 = 6386 := ⟨rfl, rfl⟩

/-- Mark 8:33 (Pym 117, 16612). -/
def v0_316 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 117 ∧ verseTotal .Greek v0_316 = 16612 := ⟨rfl, rfl⟩

/-- Mark 8:34 (Pym 138, 16894). -/
def v0_317 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota, .Tau, .Omega],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 138 ∧ verseTotal .Greek v0_317 = 16894 := ⟨rfl, rfl⟩

/-- Mark 8:35 (Pym 105, 14505). -/
def v0_318 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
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
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 105 ∧ verseTotal .Greek v0_318 = 14505 := ⟨rfl, rfl⟩

/-- Mark 8:36 (Pym 66, 8623). -/
def v0_319 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 66 ∧ verseTotal .Greek v0_319 = 8623 := ⟨rfl, rfl⟩

/-- Mark 8:37 (Pym 39, 5852). -/
def v0_320 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 39 ∧ verseTotal .Greek v0_320 = 5852 := ⟨rfl, rfl⟩

/-- Mark 8:38 (Pym 165, 22782). -/
def v0_321 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .Delta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 165 ∧ verseTotal .Greek v0_321 = 22782 := ⟨rfl, rfl⟩

/-- Mark 9:1 (Pym 131, 16801). -/
def v0_322 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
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
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Upsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 131 ∧ verseTotal .Greek v0_322 = 16801 := ⟨rfl, rfl⟩

/-- Mark 9:2 (Pym 138, 14735). -/
def v0_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Mu, .Omicron, .Rho, .Phi, .Omega, .Theta, .Eta],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 138 ∧ verseTotal .Greek v0_323 = 14735 := ⟨rfl, rfl⟩

/-- Mark 9:3 (Pym 82, 9390). -/
def v0_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Tau, .Iota, .Lambda, .Beta, .Omicron, .Nu, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha],
    [.Lambda, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota, .Alpha],
    [.Gamma, .Nu, .Alpha, .Phi, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Nu, .Alpha, .Iota]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 82 ∧ verseTotal .Greek v0_324 = 9390 := ⟨rfl, rfl⟩

/-- Mark 9:4 (Pym 53, 8477). -/
def v0_325 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 53 ∧ verseTotal .Greek v0_325 = 8477 := ⟨rfl, rfl⟩

/-- Mark 9:5 (Pym 113, 9724). -/
def v0_326 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 113 ∧ verseTotal .Greek v0_326 = 9724 := ⟨rfl, rfl⟩

/-- Mark 9:6 (Pym 37, 2543). -/
def v0_327 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Kappa, .Phi, .Omicron, .Beta, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 37 ∧ verseTotal .Greek v0_327 = 2543 := ⟨rfl, rfl⟩

/-- Mark 9:7 (Pym 99, 11780). -/
def v0_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Iota, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 99 ∧ verseTotal .Greek v0_328 = 11780 := ⟨rfl, rfl⟩

/-- Mark 9:8 (Pym 68, 5930). -/
def v0_329 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 68 ∧ verseTotal .Greek v0_329 = 5930 := ⟨rfl, rfl⟩

/-- Mark 9:9 (Pym 112, 13624). -/
def v0_330 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 112 ∧ verseTotal .Greek v0_330 = 13624 := ⟨rfl, rfl⟩

/-- Mark 9:10 (Pym 68, 8041). -/
def v0_331 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 68 ∧ verseTotal .Greek v0_331 = 8041 := ⟨rfl, rfl⟩

/-- Mark 9:11 (Pym 70, 7593). -/
def v0_332 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 70 ∧ verseTotal .Greek v0_332 = 7593 := ⟨rfl, rfl⟩

/-- Mark 9:12 (Pym 110, 11359). -/
def v0_333 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Eta, .Theta, .Eta]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 110 ∧ verseTotal .Greek v0_333 = 11359 := ⟨rfl, rfl⟩

/-- Mark 9:13 (Pym 76, 7435). -/
def v0_334 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Sigma, .Alpha],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 76 ∧ verseTotal .Greek v0_334 = 7435 := ⟨rfl, rfl⟩

/-- Mark 9:14 (Pym 85, 10322). -/
def v0_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 85 ∧ verseTotal .Greek v0_335 = 10322 := ⟨rfl, rfl⟩

/-- Mark 9:15 (Pym 72, 7942). -/
def v0_336 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Theta, .Alpha, .Mu, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 72 ∧ verseTotal .Greek v0_336 = 7942 := ⟨rfl, rfl⟩

/-- Mark 9:16 (Pym 40, 6324). -/
def v0_337 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 40 ∧ verseTotal .Greek v0_337 = 6324 := ⟨rfl, rfl⟩

/-- Mark 9:17 (Pym 77, 8206). -/
def v0_338 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 77 ∧ verseTotal .Greek v0_338 = 8206 := ⟨rfl, rfl⟩

/-- Mark 9:18 (Pym 128, 12481). -/
def v0_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Eta],
    [.Rho, .Eta, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Rho, .Iota, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Zeta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Eta, .Rho, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 128 ∧ verseTotal .Greek v0_339 = 12481 := ⟨rfl, rfl⟩

/-- Mark 9:19 (Pym 94, 11438). -/
def v0_340 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 94 ∧ verseTotal .Greek v0_340 = 11438 := ⟨rfl, rfl⟩

/-- Mark 9:20 (Pym 98, 12197). -/
def v0_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Upsilon, .Lambda, .Iota, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Phi, .Rho, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 98 ∧ verseTotal .Greek v0_341 = 12197 := ⟨rfl, rfl⟩

/-- Mark 9:21 (Pym 80, 10260). -/
def v0_342 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Sigma, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Theta, .Epsilon, .Nu]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 80 ∧ verseTotal .Greek v0_342 = 10260 := ⟨rfl, rfl⟩

/-- Mark 9:22 (Pym 99, 7965). -/
def v0_343 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Eta],
    [.Beta, .Omicron, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 99 ∧ verseTotal .Greek v0_343 = 7965 := ⟨rfl, rfl⟩

/-- Mark 9:23 (Pym 49, 7178). -/
def v0_344 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 49 ∧ verseTotal .Greek v0_344 = 7178 := ⟨rfl, rfl⟩

/-- Mark 9:24 (Pym 58, 6717). -/
def v0_345 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega],
    [.Beta, .Omicron, .Eta, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 58 ∧ verseTotal .Greek v0_345 = 6717 := ⟨rfl, rfl⟩

/-- Mark 9:25 (Pym 146, 20906). -/
def v0_346 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Tau, .Rho, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Phi, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 146 ∧ verseTotal .Greek v0_346 = 20906 := ⟨rfl, rfl⟩

/-- Mark 9:26 (Pym 84, 7233). -/
def v0_347 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Pi, .Alpha, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 84 ∧ verseTotal .Greek v0_347 = 7233 := ⟨rfl, rfl⟩

/-- Mark 9:27 (Pym 52, 6058). -/
def v0_348 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 52 ∧ verseTotal .Greek v0_348 = 6058 := ⟨rfl, rfl⟩

/-- Mark 9:28 (Pym 95, 10175). -/
def v0_349 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 95 ∧ verseTotal .Greek v0_349 = 10175 := ⟨rfl, rfl⟩

/-- Mark 9:29 (Pym 63, 6115). -/
def v0_350 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 63 ∧ verseTotal .Greek v0_350 = 6115 := ⟨rfl, rfl⟩

/-- Mark 9:30 (Pym 68, 4326). -/
def v0_351 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Nu, .Omicron, .Iota]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 68 ∧ verseTotal .Greek v0_351 = 4326 := ⟨rfl, rfl⟩

/-- Mark 9:31 (Pym 150, 16501). -/
def v0_352 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 150 ∧ verseTotal .Greek v0_352 = 16501 := ⟨rfl, rfl⟩

/-- Mark 9:32 (Pym 44, 5087). -/
def v0_353 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 44 ∧ verseTotal .Greek v0_353 = 5087 := ⟨rfl, rfl⟩

/-- Mark 9:33 (Pym 76, 7164). -/
def v0_354 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 76 ∧ verseTotal .Greek v0_354 = 7164 := ⟨rfl, rfl⟩

/-- Mark 9:34 (Pym 53, 6938). -/
def v0_355 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Iota, .Omega, .Pi, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 53 ∧ verseTotal .Greek v0_355 = 6938 := ⟨rfl, rfl⟩

/-- Mark 9:35 (Pym 98, 12079). -/
def v0_356 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 98 ∧ verseTotal .Greek v0_356 = 12079 := ⟨rfl, rfl⟩

/-- Mark 9:36 (Pym 70, 7948). -/
def v0_357 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 70 ∧ verseTotal .Greek v0_357 = 7948 := ⟨rfl, rfl⟩

/-- Mark 9:37 (Pym 107, 12460). -/
def v0_358 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omega, .Nu],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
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
    [.Delta, .Epsilon, .Chi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 107 ∧ verseTotal .Greek v0_358 = 12460 := ⟨rfl, rfl⟩

/-- Mark 9:38 (Pym 103, 10956). -/
def v0_359 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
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
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 103 ∧ verseTotal .Greek v0_359 = 10956 := ⟨rfl, rfl⟩

/-- Mark 9:39 (Pym 102, 11146). -/
def v0_360 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 102 ∧ verseTotal .Greek v0_360 = 11146 := ⟨rfl, rfl⟩

/-- Mark 9:40 (Pym 33, 4405). -/
def v0_361 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 33 ∧ verseTotal .Greek v0_361 = 4405 := ⟨rfl, rfl⟩

/-- Mark 9:41 (Pym 94, 11262). -/
def v0_362 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Tau, .Iota, .Sigma, .Eta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 94 ∧ verseTotal .Greek v0_362 = 11262 := ⟨rfl, rfl⟩

/-- Mark 9:42 (Pym 143, 17275). -/
def v0_363 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Eta],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Mu, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 143 ∧ verseTotal .Greek v0_363 = 17275 := ⟨rfl, rfl⟩

/-- Mark 9:43 (Pym 134, 13354). -/
def v0_364 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Eta],
    [.Sigma, .Epsilon],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Upsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Eta],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Tau, .Omicron],
    [.Alpha, .Sigma, .Beta, .Epsilon, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 134 ∧ verseTotal .Greek v0_364 = 13354 := ⟨rfl, rfl⟩

/-- Mark 9:45 (Pym 115, 11936). -/
def v0_365 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Eta],
    [.Sigma, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Omicron, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Chi, .Omega, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 115 ∧ verseTotal .Greek v0_365 = 11936 := ⟨rfl, rfl⟩

/-- Mark 9:47 (Pym 135, 11181). -/
def v0_366 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Eta],
    [.Sigma, .Epsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 135 ∧ verseTotal .Greek v0_366 = 11181 := ⟨rfl, rfl⟩

/-- Mark 9:48 (Pym 44, 7339). -/
def v0_367 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Sigma, .Kappa, .Omega, .Lambda, .Eta, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Omicron, .Upsilon],
    [.Sigma, .Beta, .Epsilon, .Nu, .Nu, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 44 ∧ verseTotal .Greek v0_367 = 7339 := ⟨rfl, rfl⟩

/-- Mark 9:49 (Pym 21, 1749). -/
def v0_368 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 21 ∧ verseTotal .Greek v0_368 = 1749 := ⟨rfl, rfl⟩

/-- Mark 9:50 (Pym 93, 7867). -/
def v0_369 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Lambda, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Rho, .Tau, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 93 ∧ verseTotal .Greek v0_369 = 7867 := ⟨rfl, rfl⟩

/-- Mark 10:1 (Pym 129, 13242). -/
def v0_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Omega, .Theta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 129 ∧ verseTotal .Greek v0_370 = 13242 := ⟨rfl, rfl⟩

/-- Mark 10:2 (Pym 61, 6731). -/
def v0_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 61 ∧ verseTotal .Greek v0_371 = 6731 := ⟨rfl, rfl⟩

/-- Mark 10:3 (Pym 46, 4949). -/
def v0_372 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 46 ∧ verseTotal .Greek v0_372 = 4949 := ⟨rfl, rfl⟩

/-- Mark 10:4 (Pym 58, 6277). -/
def v0_373 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 58 ∧ verseTotal .Greek v0_373 = 6277 := ⟨rfl, rfl⟩

/-- Mark 10:5 (Pym 71, 8104). -/
def v0_374 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 71 ∧ verseTotal .Greek v0_374 = 8104 := ⟨rfl, rfl⟩

/-- Mark 10:6 (Pym 43, 5237). -/
def v0_375 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Eta, .Lambda, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 43 ∧ verseTotal .Greek v0_375 = 5237 := ⟨rfl, rfl⟩

/-- Mark 10:7 (Pym 94, 10624). -/
def v0_376 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 94 ∧ verseTotal .Greek v0_376 = 10624 := ⟨rfl, rfl⟩

/-- Mark 10:8 (Pym 56, 5192). -/
def v0_377 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Iota, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 56 ∧ verseTotal .Greek v0_377 = 5192 := ⟨rfl, rfl⟩

/-- Mark 10:9 (Pym 37, 6106). -/
def v0_378 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Zeta, .Epsilon, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Omega]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 37 ∧ verseTotal .Greek v0_378 = 6106 := ⟨rfl, rfl⟩

/-- Mark 10:10 (Pym 52, 6084). -/
def v0_379 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 52 ∧ verseTotal .Greek v0_379 = 6084 := ⟨rfl, rfl⟩

/-- Mark 10:11 (Pym 69, 6475). -/
def v0_380 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Eta],
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 69 ∧ verseTotal .Greek v0_380 = 6475 := ⟨rfl, rfl⟩

/-- Mark 10:12 (Pym 51, 4737). -/
def v0_381 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 51 ∧ verseTotal .Greek v0_381 = 4737 := ⟨rfl, rfl⟩

/-- Mark 10:13 (Pym 64, 7588). -/
def v0_382 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Psi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 64 ∧ verseTotal .Greek v0_382 = 7588 := ⟨rfl, rfl⟩

/-- Mark 10:14 (Pym 113, 13932). -/
def v0_383 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 113 ∧ verseTotal .Greek v0_383 = 13932 := ⟨rfl, rfl⟩

/-- Mark 10:15 (Pym 72, 7099). -/
def v0_384 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 72 ∧ verseTotal .Greek v0_384 = 7099 := ⟨rfl, rfl⟩

/-- Mark 10:16 (Pym 53, 5001). -/
def v0_385 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota],
    [.Tau, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 53 ∧ verseTotal .Greek v0_385 = 5001 := ⟨rfl, rfl⟩

/-- Mark 10:17 (Pym 119, 13955). -/
def v0_386 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Nu, .Upsilon, .Pi, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omega]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 119 ∧ verseTotal .Greek v0_386 = 13955 := ⟨rfl, rfl⟩

/-- Mark 10:18 (Pym 58, 4965). -/
def v0_387 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 58 ∧ verseTotal .Greek v0_387 = 4965 := ⟨rfl, rfl⟩

/-- Mark 10:19 (Pym 102, 12090). -/
def v0_388 : VerseOf .Greek := [
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 102 ∧ verseTotal .Greek v0_388 = 12090 := ⟨rfl, rfl⟩

/-- Mark 10:20 (Pym 52, 6435). -/
def v0_389 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Mu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 52 ∧ verseTotal .Greek v0_389 = 6435 := ⟨rfl, rfl⟩

/-- Mark 10:21 (Pym 138, 17322). -/
def v0_390 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 138 ∧ verseTotal .Greek v0_390 = 17322 := ⟨rfl, rfl⟩

/-- Mark 10:22 (Pym 59, 7558). -/
def v0_391 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Upsilon, .Gamma, .Nu, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 59 ∧ verseTotal .Greek v0_391 = 7558 := ⟨rfl, rfl⟩

/-- Mark 10:23 (Pym 110, 13547). -/
def v0_392 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Kappa, .Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 110 ∧ verseTotal .Greek v0_392 = 13547 := ⟨rfl, rfl⟩

/-- Mark 10:24 (Pym 126, 11636). -/
def v0_393 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Mu, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Kappa, .Omicron, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 126 ∧ verseTotal .Greek v0_393 = 11636 := ⟨rfl, rfl⟩

/-- Mark 10:25 (Pym 96, 9183). -/
def v0_394 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Upsilon, .Mu, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Alpha, .Phi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 96 ∧ verseTotal .Greek v0_394 = 9183 := ⟨rfl, rfl⟩

/-- Mark 10:26 (Pym 63, 7636). -/
def v0_395 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 63 ∧ verseTotal .Greek v0_395 = 7636 := ⟨rfl, rfl⟩

/-- Mark 10:27 (Pym 82, 10268). -/
def v0_396 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 82 ∧ verseTotal .Greek v0_396 = 10268 := ⟨rfl, rfl⟩

/-- Mark 10:28 (Pym 64, 5814). -/
def v0_397 : VerseOf .Greek := [
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 64 ∧ verseTotal .Greek v0_397 = 5814 := ⟨rfl, rfl⟩

/-- Mark 10:29 (Pym 123, 11780). -/
def v0_398 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .SigmaFinal],
    [.Eta],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 123 ∧ verseTotal .Greek v0_398 = 11780 := ⟨rfl, rfl⟩

/-- Mark 10:30 (Pym 140, 18747). -/
def v0_399 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Pi, .Lambda, .Alpha, .Sigma, .Iota, .Omicron, .Nu, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 140 ∧ verseTotal .Greek v0_399 = 18747 := ⟨rfl, rfl⟩
