/-!
# The Tapestry — NT 12-Col, part 1 of 1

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


/-- Colossians 1:1 (Pym 62, 6947). -/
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
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 62 ∧ verseTotal .Greek v0_0 = 6947 := ⟨rfl, rfl⟩

/-- Colossians 1:2 (Pym 82, 9423). -/
def v0_1 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Lambda, .Omicron, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 82 ∧ verseTotal .Greek v0_1 = 9423 := ⟨rfl, rfl⟩

/-- Colossians 1:3 (Pym 76, 13613). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 76 ∧ verseTotal .Greek v0_2 = 13613 := ⟨rfl, rfl⟩

/-- Colossians 1:4 (Pym 74, 10304). -/
def v0_3 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 74 ∧ verseTotal .Greek v0_3 = 10304 := ⟨rfl, rfl⟩

/-- Colossians 1:5 (Pym 89, 9075). -/
def v0_4 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 89 ∧ verseTotal .Greek v0_4 = 9075 := ⟨rfl, rfl⟩

/-- Colossians 1:6 (Pym 141, 16757). -/
def v0_5 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 141 ∧ verseTotal .Greek v0_5 = 16757 := ⟨rfl, rfl⟩

/-- Colossians 1:7 (Pym 84, 12441). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 84 ∧ verseTotal .Greek v0_6 = 12441 := ⟨rfl, rfl⟩

/-- Colossians 1:8 (Pym 38, 4184). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 38 ∧ verseTotal .Greek v0_7 = 4184 := ⟨rfl, rfl⟩

/-- Colossians 1:9 (Pym 151, 17455). -/
def v0_8 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Eta]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 151 ∧ verseTotal .Greek v0_8 = 17455 := ⟨rfl, rfl⟩

/-- Colossians 1:10 (Pym 104, 12272). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 104 ∧ verseTotal .Greek v0_9 = 12272 := ⟨rfl, rfl⟩

/-- Colossians 1:11 (Pym 89, 8733). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 89 ∧ verseTotal .Greek v0_10 = 8733 := ⟨rfl, rfl⟩

/-- Colossians 1:12 (Pym 74, 14325). -/
def v0_11 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Tau, .Omega],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Omega, .Tau, .Iota]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 74 ∧ verseTotal .Greek v0_11 = 14325 := ⟨rfl, rfl⟩

/-- Colossians 1:13 (Pym 86, 10852). -/
def v0_12 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Rho, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 86 ∧ verseTotal .Greek v0_12 = 10852 := ⟨rfl, rfl⟩

/-- Colossians 1:14 (Pym 43, 7600). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 43 ∧ verseTotal .Greek v0_13 = 7600 := ⟨rfl, rfl⟩

/-- Colossians 1:15 (Pym 51, 8720). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Omicron, .Rho, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 51 ∧ verseTotal .Greek v0_14 = 8720 := ⟨rfl, rfl⟩

/-- Colossians 1:16 (Pym 145, 15481). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Omicron, .Rho, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Tau, .Eta, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 145 ∧ verseTotal .Greek v0_15 = 15481 := ⟨rfl, rfl⟩

/-- Colossians 1:17 (Pym 48, 6656). -/
def v0_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 48 ∧ verseTotal .Greek v0_16 = 6656 := ⟨rfl, rfl⟩

/-- Colossians 1:18 (Pym 104, 15616). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Epsilon, .Upsilon, .Omega, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 104 ∧ verseTotal .Greek v0_17 = 15616 := ⟨rfl, rfl⟩

/-- Colossians 1:19 (Pym 40, 4898). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 40 ∧ verseTotal .Greek v0_18 = 4898 := ⟨rfl, rfl⟩

/-- Colossians 1:20 (Pym 121, 13998). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 121 ∧ verseTotal .Greek v0_19 = 13998 := ⟨rfl, rfl⟩

/-- Colossians 1:21 (Pym 75, 8002). -/
def v0_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 75 ∧ verseTotal .Greek v0_20 = 8002 := ⟨rfl, rfl⟩

/-- Colossians 1:22 (Pym 116, 15251). -/
def v0_21 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Eta, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 116 ∧ verseTotal .Greek v0_21 = 15251 := ⟨rfl, rfl⟩

/-- Colossians 1:23 (Pym 168, 16580). -/
def v0_22 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Kappa, .Iota, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 168 ∧ verseTotal .Greek v0_22 = 16580 := ⟨rfl, rfl⟩

/-- Colossians 1:24 (Pym 123, 19510). -/
def v0_23 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omega],
    [.Tau, .Alpha],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 123 ∧ verseTotal .Greek v0_23 = 19510 := ⟨rfl, rfl⟩

/-- Colossians 1:25 (Pym 89, 8806). -/
def v0_24 : VerseOf .Greek := [
    [.Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 89 ∧ verseTotal .Greek v0_24 = 8806 := ⟨rfl, rfl⟩

/-- Colossians 1:26 (Pym 83, 12158). -/
def v0_25 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Omega, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 83 ∧ verseTotal .Greek v0_25 = 12158 := ⟨rfl, rfl⟩

/-- Colossians 1:27 (Pym 107, 13458). -/
def v0_26 : VerseOf .Greek := [
    [.Omicron, .Iota, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 107 ∧ verseTotal .Greek v0_26 = 13458 := ⟨rfl, rfl⟩

/-- Colossians 1:28 (Pym 126, 13977). -/
def v0_27 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 126 ∧ verseTotal .Greek v0_27 = 13977 := ⟨rfl, rfl⟩

/-- Colossians 1:29 (Pym 75, 6571). -/
def v0_28 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega],
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 75 ∧ verseTotal .Greek v0_28 = 6571 := ⟨rfl, rfl⟩

/-- Colossians 2:1 (Pym 94, 11798). -/
def v0_29 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Omicron, .Rho, .Alpha, .Kappa, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 94 ∧ verseTotal .Greek v0_29 = 11798 := ⟨rfl, rfl⟩

/-- Colossians 2:2 (Pym 129, 16877). -/
def v0_30 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 129 ∧ verseTotal .Greek v0_30 = 16877 := ⟨rfl, rfl⟩

/-- Colossians 2:3 (Pym 52, 7473). -/
def v0_31 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Upsilon, .Phi, .Omicron, .Iota]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 52 ∧ verseTotal .Greek v0_31 = 7473 := ⟨rfl, rfl⟩

/-- Colossians 2:4 (Pym 48, 3957). -/
def v0_32 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Theta, .Alpha, .Nu, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 48 ∧ verseTotal .Greek v0_32 = 3957 := ⟨rfl, rfl⟩

/-- Colossians 2:5 (Pym 110, 15616). -/
def v0_33 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 110 ∧ verseTotal .Greek v0_33 = 15616 := ⟨rfl, rfl⟩

/-- Colossians 2:6 (Pym 57, 8059). -/
def v0_34 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 57 ∧ verseTotal .Greek v0_34 = 8059 := ⟨rfl, rfl⟩

/-- Colossians 2:7 (Pym 99, 10690). -/
def v0_35 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Rho, .Iota, .Zeta, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Chi, .Theta, .Eta, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 99 ∧ verseTotal .Greek v0_35 = 10690 := ⟨rfl, rfl⟩

/-- Colossians 2:8 (Pym 127, 17295). -/
def v0_36 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Upsilon, .Lambda, .Alpha, .Gamma, .Omega, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 127 ∧ verseTotal .Greek v0_36 = 17295 := ⟨rfl, rfl⟩

/-- Colossians 2:9 (Pym 49, 7773). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 49 ∧ verseTotal .Greek v0_37 = 7773 := ⟨rfl, rfl⟩

/-- Colossians 2:10 (Pym 60, 7157). -/
def v0_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 60 ∧ verseTotal .Greek v0_38 = 7157 := ⟨rfl, rfl⟩

/-- Colossians 2:11 (Pym 92, 12417). -/
def v0_39 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Tau, .Mu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Alpha, .Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 92 ∧ verseTotal .Greek v0_39 = 12417 := ⟨rfl, rfl⟩

/-- Colossians 2:12 (Pym 102, 15718). -/
def v0_40 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Tau, .Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Omega],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 102 ∧ verseTotal .Greek v0_40 = 15718 := ⟨rfl, rfl⟩

/-- Colossians 2:13 (Pym 123, 16837). -/
def v0_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 123 ∧ verseTotal .Greek v0_41 = 16837 := ⟨rfl, rfl⟩

/-- Colossians 2:14 (Pym 102, 13885). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Gamma, .Rho, .Alpha, .Phi, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Eta, .Rho, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 102 ∧ verseTotal .Greek v0_42 = 13885 := ⟨rfl, rfl⟩

/-- Colossians 2:15 (Pym 80, 9040). -/
def v0_43 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Theta, .Rho, .Iota, .Alpha, .Mu, .Beta, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 80 ∧ verseTotal .Greek v0_43 = 9040 := ⟨rfl, rfl⟩

/-- Colossians 2:16 (Pym 68, 7711). -/
def v0_44 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Beta, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Eta],
    [.Nu, .Omicron, .Upsilon, .Mu, .Eta, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 68 ∧ verseTotal .Greek v0_44 = 7711 := ⟨rfl, rfl⟩

/-- Colossians 2:17 (Pym 40, 7192). -/
def v0_45 : VerseOf .Greek := [
    [.Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Kappa, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 40 ∧ verseTotal .Greek v0_45 = 7192 := ⟨rfl, rfl⟩

/-- Colossians 2:18 (Pym 121, 15887). -/
def v0_46 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Rho, .Alpha, .Beta, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Rho, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha],
    [.Epsilon, .Omicron, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Beta, .Alpha, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .Kappa, .Eta],
    [.Phi, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 121 ∧ verseTotal .Greek v0_46 = 15887 := ⟨rfl, rfl⟩

/-- Colossians 2:19 (Pym 110, 14473). -/
def v0_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Xi, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Xi, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 110 ∧ verseTotal .Greek v0_47 = 14473 := ⟨rfl, rfl⟩

/-- Colossians 2:20 (Pym 73, 12558). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 73 ∧ verseTotal .Greek v0_48 = 12558 := ⟨rfl, rfl⟩

/-- Colossians 2:21 (Pym 23, 1717). -/
def v0_49 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Psi, .Eta],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Theta, .Iota, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 23 ∧ verseTotal .Greek v0_49 = 1717 := ⟨rfl, rfl⟩

/-- Colossians 2:22 (Pym 71, 8228). -/
def v0_50 : VerseOf .Greek := [
    [.Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Chi, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Nu, .Tau, .Alpha, .Lambda, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 71 ∧ verseTotal .Greek v0_50 = 8228 := ⟨rfl, rfl⟩

/-- Colossians 2:23 (Pym 113, 11180). -/
def v0_51 : VerseOf .Greek := [
    [.Alpha, .Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Lambda, .Omicron, .Theta, .Rho, .Eta, .Sigma, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .Delta, .Iota, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Mu, .Eta],
    [.Tau, .Iota, .Nu, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Sigma, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 113 ∧ verseTotal .Greek v0_51 = 11180 := ⟨rfl, rfl⟩

/-- Colossians 3:1 (Pym 74, 10897). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Alpha, .Nu, .Omega],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 74 ∧ verseTotal .Greek v0_52 = 10897 := ⟨rfl, rfl⟩

/-- Colossians 3:2 (Pym 26, 3355). -/
def v0_53 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Alpha, .Nu, .Omega],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 26 ∧ verseTotal .Greek v0_53 = 3355 := ⟨rfl, rfl⟩

/-- Colossians 3:3 (Pym 50, 9369). -/
def v0_54 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Pi, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 50 ∧ verseTotal .Greek v0_54 = 9369 := ⟨rfl, rfl⟩

/-- Colossians 3:4 (Pym 66, 11158). -/
def v0_55 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 66 ∧ verseTotal .Greek v0_55 = 11158 := ⟨rfl, rfl⟩

/-- Colossians 3:5 (Pym 103, 8517). -/
def v0_56 : VerseOf .Greek := [
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Iota, .Alpha]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 103 ∧ verseTotal .Greek v0_56 = 8517 := ⟨rfl, rfl⟩

/-- Colossians 3:6 (Pym 46, 5453). -/
def v0_57 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 46 ∧ verseTotal .Greek v0_57 = 5453 := ⟨rfl, rfl⟩

/-- Colossians 3:7 (Pym 47, 4676). -/
def v0_58 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 47 ∧ verseTotal .Greek v0_58 = 4676 := ⟨rfl, rfl⟩

/-- Colossians 3:8 (Pym 84, 8472). -/
def v0_59 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 84 ∧ verseTotal .Greek v0_59 = 8472 := ⟨rfl, rfl⟩

/-- Colossians 3:9 (Pym 72, 7906). -/
def v0_60 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Xi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 72 ∧ verseTotal .Greek v0_60 = 7906 := ⟨rfl, rfl⟩

/-- Colossians 3:10 (Pym 76, 7341). -/
def v0_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 76 ∧ verseTotal .Greek v0_61 = 7341 := ⟨rfl, rfl⟩

/-- Colossians 3:11 (Pym 104, 9455). -/
def v0_62 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Upsilon, .Theta, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 104 ∧ verseTotal .Greek v0_62 = 9455 := ⟨rfl, rfl⟩

/-- Colossians 3:12 (Pym 108, 12205). -/
def v0_63 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omicron, .Upsilon],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Alpha],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 108 ∧ verseTotal .Greek v0_63 = 12205 := ⟨rfl, rfl⟩

/-- Colossians 3:13 (Pym 102, 12702). -/
def v0_64 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Mu, .Phi, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 102 ∧ verseTotal .Greek v0_64 = 12702 := ⟨rfl, rfl⟩

/-- Colossians 3:14 (Pym 55, 5906). -/
def v0_65 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu, .Delta, .Epsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 55 ∧ verseTotal .Greek v0_65 = 5906 := ⟨rfl, rfl⟩

/-- Colossians 3:15 (Pym 94, 10656). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Beta, .Rho, .Alpha, .Beta, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 94 ∧ verseTotal .Greek v0_66 = 10656 := ⟨rfl, rfl⟩

/-- Colossians 3:16 (Pym 151, 21538). -/
def v0_67 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Psi, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Delta, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Alpha, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 151 ∧ verseTotal .Greek v0_67 = 21538 := ⟨rfl, rfl⟩

/-- Colossians 3:17 (Pym 87, 11947). -/
def v0_68 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 87 ∧ verseTotal .Greek v0_68 = 11947 := ⟨rfl, rfl⟩

/-- Colossians 3:18 (Pym 48, 5685). -/
def v0_69 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 48 ∧ verseTotal .Greek v0_69 = 5685 := ⟨rfl, rfl⟩

/-- Colossians 3:19 (Pym 51, 3938). -/
def v0_70 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Iota, .Kappa, .Rho, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 51 ∧ verseTotal .Greek v0_70 = 3938 := ⟨rfl, rfl⟩

/-- Colossians 3:20 (Pym 66, 8405). -/
def v0_71 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 66 ∧ verseTotal .Greek v0_71 = 8405 := ⟨rfl, rfl⟩

/-- Colossians 3:21 (Pym 44, 4851). -/
def v0_72 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Epsilon, .Theta, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Theta, .Upsilon, .Mu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 44 ∧ verseTotal .Greek v0_72 = 4851 := ⟨rfl, rfl⟩

/-- Colossians 3:22 (Pym 119, 12265). -/
def v0_73 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Delta, .Omicron, .Upsilon, .Lambda, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 119 ∧ verseTotal .Greek v0_73 = 12265 := ⟨rfl, rfl⟩

/-- Colossians 3:23 (Pym 50, 8138). -/
def v0_74 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 50 ∧ verseTotal .Greek v0_74 = 8138 := ⟨rfl, rfl⟩

/-- Colossians 3:24 (Pym 80, 11233). -/
def v0_75 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 80 ∧ verseTotal .Greek v0_75 = 11233 := ⟨rfl, rfl⟩

/-- Colossians 3:25 (Pym 52, 5365). -/
def v0_76 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Omicron, .Mu, .Iota, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Psi, .Iota, .Alpha]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 52 ∧ verseTotal .Greek v0_76 = 5365 := ⟨rfl, rfl⟩

/-- Colossians 4:1 (Pym 87, 9573). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Iota, .Sigma, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 87 ∧ verseTotal .Greek v0_77 = 9573 := ⟨rfl, rfl⟩

/-- Colossians 4:2 (Pym 54, 6822). -/
def v0_78 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 54 ∧ verseTotal .Greek v0_78 = 6822 := ⟨rfl, rfl⟩

/-- Colossians 4:3 (Pym 99, 9953). -/
def v0_79 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Eta],
    [.Eta, .Mu, .Iota, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Alpha, .Iota]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 99 ∧ verseTotal .Greek v0_79 = 9953 := ⟨rfl, rfl⟩

/-- Colossians 4:4 (Pym 29, 4632). -/
def v0_80 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 29 ∧ verseTotal .Greek v0_80 = 4632 := ⟨rfl, rfl⟩

/-- Colossians 4:5 (Pym 52, 5180). -/
def v0_81 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 52 ∧ verseTotal .Greek v0_81 = 5180 := ⟨rfl, rfl⟩

/-- Colossians 4:6 (Pym 77, 8902). -/
def v0_82 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Alpha, .Lambda, .Alpha, .Tau, .Iota],
    [.Eta, .Rho, .Tau, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 77 ∧ verseTotal .Greek v0_82 = 8902 := ⟨rfl, rfl⟩

/-- Colossians 4:7 (Pym 84, 10081). -/
def v0_83 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 84 ∧ verseTotal .Greek v0_83 = 10081 := ⟨rfl, rfl⟩

/-- Colossians 4:8 (Pym 73, 9385). -/
def v0_84 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 73 ∧ verseTotal .Greek v0_84 = 9385 := ⟨rfl, rfl⟩

/-- Colossians 4:9 (Pym 71, 13007). -/
def v0_85 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu],
    [.Omicron, .Nu, .Eta, .Sigma, .Iota, .Mu, .Omega],
    [.Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 71 ∧ verseTotal .Greek v0_85 = 13007 := ⟨rfl, rfl⟩

/-- Colossians 4:10 (Pym 111, 11808). -/
def v0_86 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Psi, .Iota, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 111 ∧ verseTotal .Greek v0_86 = 11808 := ⟨rfl, rfl⟩

/-- Colossians 4:11 (Pym 113, 9796). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Iota, .Alpha]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 113 ∧ verseTotal .Greek v0_87 = 9796 := ⟨rfl, rfl⟩

/-- Colossians 4:12 (Pym 141, 16955). -/
def v0_88 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 141 ∧ verseTotal .Greek v0_88 = 16955 := ⟨rfl, rfl⟩

/-- Colossians 4:13 (Pym 73, 10105). -/
def v0_89 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Pi, .Omicron, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 73 ∧ verseTotal .Greek v0_89 = 10105 := ⟨rfl, rfl⟩

/-- Colossians 4:14 (Pym 43, 3735). -/
def v0_90 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 43 ∧ verseTotal .Greek v0_90 = 3735 := ⟨rfl, rfl⟩

/-- Colossians 4:15 (Pym 69, 6338). -/
def v0_91 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Mu, .Phi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 69 ∧ verseTotal .Greek v0_91 = 6338 := ⟨rfl, rfl⟩

/-- Colossians 4:16 (Pym 113, 9223). -/
def v0_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Tau, .Epsilon]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 113 ∧ verseTotal .Greek v0_92 = 9223 := ⟨rfl, rfl⟩

/-- Colossians 4:17 (Pym 66, 5984). -/
def v0_93 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Pi, .Pi, .Omega],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 66 ∧ verseTotal .Greek v0_93 = 5984 := ⟨rfl, rfl⟩

/-- Colossians 4:18 (Pym 61, 8924). -/
def v0_94 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 61 ∧ verseTotal .Greek v0_94 = 8924 := ⟨rfl, rfl⟩
