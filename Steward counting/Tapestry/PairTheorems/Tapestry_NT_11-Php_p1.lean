/-!
# The Tapestry — NT 11-Php, part 1 of 1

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


/-- Philippians 1:1 (Pym 108, 12652). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 108 ∧ verseTotal .Greek v0_0 = 12652 := ⟨rfl, rfl⟩

/-- Philippians 1:2 (Pym 56, 7306). -/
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

/-- Philippians 1:3 (Pym 35, 6928). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 35 ∧ verseTotal .Greek v0_2 = 6928 := ⟨rfl, rfl⟩

/-- Philippians 1:4 (Pym 64, 7926). -/
def v0_3 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Eta, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 64 ∧ verseTotal .Greek v0_3 = 7926 := ⟨rfl, rfl⟩

/-- Philippians 1:5 (Pym 60, 8348). -/
def v0_4 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 60 ∧ verseTotal .Greek v0_4 = 8348 := ⟨rfl, rfl⟩

/-- Philippians 1:6 (Pym 81, 9197). -/
def v0_5 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Nu, .Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 81 ∧ verseTotal .Greek v0_5 = 9197 := ⟨rfl, rfl⟩

/-- Philippians 1:7 (Pym 171, 21073). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 171 ∧ verseTotal .Greek v0_6 = 21073 := ⟨rfl, rfl⟩

/-- Philippians 1:8 (Pym 60, 9003). -/
def v0_7 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 60 ∧ verseTotal .Greek v0_7 = 9003 := ⟨rfl, rfl⟩

/-- Philippians 1:9 (Pym 85, 7976). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 85 ∧ verseTotal .Greek v0_8 = 7976 := ⟨rfl, rfl⟩

/-- Philippians 1:10 (Pym 77, 6440). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Lambda, .Iota, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 77 ∧ verseTotal .Greek v0_9 = 6440 := ⟨rfl, rfl⟩

/-- Philippians 1:11 (Pym 69, 6556). -/
def v0_10 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 69 ∧ verseTotal .Greek v0_10 = 6556 := ⟨rfl, rfl⟩

/-- Philippians 1:12 (Pym 79, 7241). -/
def v0_11 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Pi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 79 ∧ verseTotal .Greek v0_11 = 7241 := ⟨rfl, rfl⟩

/-- Philippians 1:13 (Pym 77, 13056). -/
def v0_12 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 77 ∧ verseTotal .Greek v0_12 = 13056 := ⟨rfl, rfl⟩

/-- Philippians 1:14 (Pym 94, 12719). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Lambda, .Mu, .Alpha, .Nu],
    [.Alpha, .Phi, .Omicron, .Beta, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 94 ∧ verseTotal .Greek v0_13 = 12719 := ⟨rfl, rfl⟩

/-- Philippians 1:15 (Pym 68, 6238). -/
def v0_14 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 68 ∧ verseTotal .Greek v0_14 = 6238 := ⟨rfl, rfl⟩

/-- Philippians 1:16 (Pym 54, 3820). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Iota, .Mu, .Alpha, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 54 ∧ verseTotal .Greek v0_15 = 3820 := ⟨rfl, rfl⟩

/-- Philippians 1:17 (Pym 82, 8432). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Gamma, .Nu, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 82 ∧ verseTotal .Greek v0_16 = 8432 := ⟨rfl, rfl⟩

/-- Philippians 1:18 (Pym 96, 11202). -/
def v0_17 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Rho, .Omicron, .Pi, .Omega],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 96 ∧ verseTotal .Greek v0_17 = 11202 := ⟨rfl, rfl⟩

/-- Philippians 1:19 (Pym 94, 12627). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 94 ∧ verseTotal .Greek v0_18 = 12627 := ⟨rfl, rfl⟩

/-- Philippians 1:20 (Pym 147, 15668). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 147 ∧ verseTotal .Greek v0_19 = 15668 := ⟨rfl, rfl⟩

/-- Philippians 1:21 (Pym 39, 3220). -/
def v0_20 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Zeta, .Eta, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Epsilon, .Rho, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 39 ∧ verseTotal .Greek v0_20 = 3220 := ⟨rfl, rfl⟩

/-- Philippians 1:22 (Pym 58, 6175). -/
def v0_21 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Zeta, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Rho, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Omega]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 58 ∧ verseTotal .Greek v0_21 = 6175 := ⟨rfl, rfl⟩

/-- Philippians 1:23 (Pym 87, 11487). -/
def v0_22 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Kappa, .Rho, .Epsilon, .Iota, .Sigma, .Sigma, .Omicron, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 87 ∧ verseTotal .Greek v0_22 = 11487 := ⟨rfl, rfl⟩

/-- Philippians 1:24 (Pym 41, 2664). -/
def v0_23 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 41 ∧ verseTotal .Greek v0_23 = 2664 := ⟨rfl, rfl⟩

/-- Philippians 1:25 (Pym 83, 10961). -/
def v0_24 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Kappa, .Omicron, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 83 ∧ verseTotal .Greek v0_24 = 10961 := ⟨rfl, rfl⟩

/-- Philippians 1:26 (Pym 76, 9832). -/
def v0_25 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Mu, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 76 ∧ verseTotal .Greek v0_25 = 9832 := ⟨rfl, rfl⟩

/-- Philippians 1:27 (Pym 153, 22059). -/
def v0_26 : VerseOf .Greek := [
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Theta, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 153 ∧ verseTotal .Greek v0_26 = 22059 := ⟨rfl, rfl⟩

/-- Philippians 1:28 (Pym 101, 12676). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 101 ∧ verseTotal .Greek v0_27 = 12676 := ⟨rfl, rfl⟩

/-- Philippians 1:29 (Pym 79, 10829). -/
def v0_28 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 79 ∧ verseTotal .Greek v0_28 = 10829 := ⟨rfl, rfl⟩

/-- Philippians 1:30 (Pym 55, 5547). -/
def v0_29 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omega, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 55 ∧ verseTotal .Greek v0_29 = 5547 := ⟨rfl, rfl⟩

/-- Philippians 2:1 (Pym 93, 9972). -/
def v0_30 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omicron, .Iota]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 93 ∧ verseTotal .Greek v0_30 = 9972 := ⟨rfl, rfl⟩

/-- Philippians 2:2 (Pym 79, 12459). -/
def v0_31 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Psi, .Upsilon, .Chi, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 79 ∧ verseTotal .Greek v0_31 = 12459 := ⟨rfl, rfl⟩

/-- Philippians 2:3 (Pym 88, 8343). -/
def v0_32 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Delta, .Omicron, .Xi, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 88 ∧ verseTotal .Greek v0_32 = 8343 := ⟨rfl, rfl⟩

/-- Philippians 2:4 (Pym 49, 6166). -/
def v0_33 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Iota]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 49 ∧ verseTotal .Greek v0_33 = 6166 := ⟨rfl, rfl⟩

/-- Philippians 2:5 (Pym 36, 5589). -/
def v0_34 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 36 ∧ verseTotal .Greek v0_34 = 5589 := ⟨rfl, rfl⟩

/-- Philippians 2:6 (Pym 51, 7034). -/
def v0_35 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Omicron, .Rho, .Phi, .Eta],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Mu, .Omicron, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 51 ∧ verseTotal .Greek v0_35 = 7034 := ⟨rfl, rfl⟩

/-- Philippians 2:7 (Pym 91, 12661). -/
def v0_36 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Mu, .Omicron, .Rho, .Phi, .Eta, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 91 ∧ verseTotal .Greek v0_36 = 12661 := ⟨rfl, rfl⟩

/-- Philippians 2:8 (Pym 61, 7570). -/
def v0_37 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 61 ∧ verseTotal .Greek v0_37 = 7570 := ⟨rfl, rfl⟩

/-- Philippians 2:9 (Pym 63, 8767). -/
def v0_38 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 63 ∧ verseTotal .Greek v0_38 = 8767 := ⟨rfl, rfl⟩

/-- Philippians 2:10 (Pym 66, 8370). -/
def v0_39 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu],
    [.Gamma, .Omicron, .Nu, .Upsilon],
    [.Kappa, .Alpha, .Mu, .Psi, .Eta],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Chi, .Theta, .Omicron, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 66 ∧ verseTotal .Greek v0_39 = 8370 := ⟨rfl, rfl⟩

/-- Philippians 2:11 (Pym 67, 7605). -/
def v0_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 67 ∧ verseTotal .Greek v0_40 = 7605 := ⟨rfl, rfl⟩

/-- Philippians 2:12 (Pym 140, 18537). -/
def v0_41 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 140 ∧ verseTotal .Greek v0_41 = 18537 := ⟨rfl, rfl⟩

/-- Philippians 2:13 (Pym 65, 5533). -/
def v0_42 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 65 ∧ verseTotal .Greek v0_42 = 5533 := ⟨rfl, rfl⟩

/-- Philippians 2:14 (Pym 40, 5440). -/
def v0_43 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omega, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 40 ∧ verseTotal .Greek v0_43 = 5440 := ⟨rfl, rfl⟩

/-- Philippians 2:15 (Pym 107, 10444). -/
def v0_44 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Epsilon, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Omega, .Mu, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Sigma, .Tau, .Eta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 107 ∧ verseTotal .Greek v0_44 = 10444 := ⟨rfl, rfl⟩

/-- Philippians 2:16 (Pym 89, 8888). -/
def v0_45 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Sigma, .Alpha]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 89 ∧ verseTotal .Greek v0_45 = 8888 := ⟨rfl, rfl⟩

/-- Philippians 2:17 (Pym 80, 10441). -/
def v0_46 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Pi, .Epsilon, .Nu, .Delta, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 80 ∧ verseTotal .Greek v0_46 = 10441 := ⟨rfl, rfl⟩

/-- Philippians 2:18 (Pym 39, 4632). -/
def v0_47 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 39 ∧ verseTotal .Greek v0_47 = 4632 := ⟨rfl, rfl⟩

/-- Philippians 2:19 (Pym 72, 13109). -/
def v0_48 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Upsilon, .Psi, .Upsilon, .Chi, .Omega],
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 72 ∧ verseTotal .Greek v0_48 = 13109 := ⟨rfl, rfl⟩

/-- Philippians 2:20 (Pym 52, 8444). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omega],
    [.Iota, .Sigma, .Omicron, .Psi, .Upsilon, .Chi, .Omicron, .Nu],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Gamma, .Nu, .Eta, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 52 ∧ verseTotal .Greek v0_49 = 8444 := ⟨rfl, rfl⟩

/-- Philippians 2:21 (Pym 43, 6861). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 43 ∧ verseTotal .Greek v0_50 = 6861 := ⟨rfl, rfl⟩

/-- Philippians 2:22 (Pym 74, 8605). -/
def v0_51 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 74 ∧ verseTotal .Greek v0_51 = 8605 := ⟨rfl, rfl⟩

/-- Philippians 2:23 (Pym 49, 7459). -/
def v0_52 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Phi, .Iota, .Delta, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 49 ∧ verseTotal .Greek v0_52 = 7459 := ⟨rfl, rfl⟩

/-- Philippians 2:24 (Pym 42, 5698). -/
def v0_53 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 42 ∧ verseTotal .Greek v0_53 = 5698 := ⟨rfl, rfl⟩

/-- Philippians 2:25 (Pym 123, 14022). -/
def v0_54 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Omicron, .Delta, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 123 ∧ verseTotal .Greek v0_54 = 14022 := ⟨rfl, rfl⟩

/-- Philippians 2:26 (Pym 62, 5914). -/
def v0_55 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omega, .Nu],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Eta, .Mu, .Omicron, .Nu, .Omega, .Nu],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 62 ∧ verseTotal .Greek v0_55 = 5914 := ⟨rfl, rfl⟩

/-- Philippians 2:27 (Pym 99, 8687). -/
def v0_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Epsilon, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Upsilon, .Pi, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Upsilon, .Pi, .Eta, .Nu],
    [.Sigma, .Chi, .Omega]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 99 ∧ verseTotal .Greek v0_56 = 8687 := ⟨rfl, rfl⟩

/-- Philippians 2:28 (Pym 68, 9998). -/
def v0_57 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Lambda, .Upsilon, .Pi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omega]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 68 ∧ verseTotal .Greek v0_57 = 9998 := ⟨rfl, rfl⟩

/-- Philippians 2:29 (Pym 69, 10552). -/
def v0_58 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Iota, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 69 ∧ verseTotal .Greek v0_58 = 10552 := ⟨rfl, rfl⟩

/-- Philippians 2:30 (Pym 108, 13994). -/
def v0_59 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 108 ∧ verseTotal .Greek v0_59 = 13994 := ⟨rfl, rfl⟩

/-- Philippians 3:1 (Pym 79, 8912). -/
def v0_60 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Kappa, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .SigmaFinal]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 79 ∧ verseTotal .Greek v0_60 = 8912 := ⟨rfl, rfl⟩

/-- Philippians 3:2 (Pym 59, 6361). -/
def v0_61 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Nu, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Tau, .Omicron, .Mu, .Eta, .Nu]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 59 ∧ verseTotal .Greek v0_61 = 6361 := ⟨rfl, rfl⟩

/-- Philippians 3:3 (Pym 96, 10715). -/
def v0_62 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Omicron, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Omicron, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 96 ∧ verseTotal .Greek v0_62 = 10715 := ⟨rfl, rfl⟩

/-- Philippians 3:4 (Pym 74, 6118). -/
def v0_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 74 ∧ verseTotal .Greek v0_63 = 6118 := ⟨rfl, rfl⟩

/-- Philippians 3:5 (Pym 79, 6950). -/
def v0_64 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Omicron, .Kappa, .Tau, .Alpha, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Nu, .Iota, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 79 ∧ verseTotal .Greek v0_64 = 6950 := ⟨rfl, rfl⟩

/-- Philippians 3:6 (Pym 68, 6770). -/
def v0_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Kappa, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 68 ∧ verseTotal .Greek v0_65 = 6770 := ⟨rfl, rfl⟩

/-- Philippians 3:7 (Pym 49, 3692). -/
def v0_66 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Tau, .Iota, .Nu, .Alpha],
    [.Eta, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Gamma, .Eta, .Mu, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Zeta, .Eta, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 49 ∧ verseTotal .Greek v0_66 = 3692 := ⟨rfl, rfl⟩

/-- Philippians 3:8 (Pym 139, 16330). -/
def v0_67 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Gamma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Zeta, .Eta, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Chi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Omicron, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Sigma, .Kappa, .Upsilon, .Beta, .Alpha, .Lambda, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omega]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 139 ∧ verseTotal .Greek v0_67 = 16330 := ⟨rfl, rfl⟩

/-- Philippians 3:9 (Pym 101, 12756). -/
def v0_68 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 101 ∧ verseTotal .Greek v0_68 = 12756 := ⟨rfl, rfl⟩

/-- Philippians 3:10 (Pym 99, 15672). -/
def v0_69 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Mu, .Omicron, .Rho, .Phi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 99 ∧ verseTotal .Greek v0_69 = 15672 := ⟨rfl, rfl⟩

/-- Philippians 3:11 (Pym 42, 5634). -/
def v0_70 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 42 ∧ verseTotal .Greek v0_70 = 5634 := ⟨rfl, rfl⟩

/-- Philippians 3:12 (Pym 77, 10543). -/
def v0_71 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Eta],
    [.Eta, .Delta, .Eta],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Mu, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Kappa, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Omega],
    [.Epsilon, .Phi],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 77 ∧ verseTotal .Greek v0_71 = 10543 := ⟨rfl, rfl⟩

/-- Philippians 3:13 (Pym 98, 8294). -/
def v0_72 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Lambda, .Eta, .Phi, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 98 ∧ verseTotal .Greek v0_72 = 8294 := ⟨rfl, rfl⟩

/-- Philippians 3:14 (Pym 61, 9900). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Rho, .Alpha, .Beta, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omega],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 61 ∧ verseTotal .Greek v0_73 = 9900 := ⟨rfl, rfl⟩

/-- Philippians 3:15 (Pym 75, 10203). -/
def v0_74 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 75 ∧ verseTotal .Greek v0_74 = 10203 := ⟨rfl, rfl⟩

/-- Philippians 3:16 (Pym 31, 5110). -/
def v0_75 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 31 ∧ verseTotal .Greek v0_75 = 5110 := ⟨rfl, rfl⟩

/-- Philippians 3:17 (Pym 78, 10413). -/
def v0_76 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Pi, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 78 ∧ verseTotal .Greek v0_76 = 10413 := ⟨rfl, rfl⟩

/-- Philippians 3:18 (Pym 91, 12808). -/
def v0_77 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 91 ∧ verseTotal .Greek v0_77 = 12808 := ⟨rfl, rfl⟩

/-- Philippians 3:19 (Pym 75, 9702). -/
def v0_78 : VerseOf .Greek := [
    [.Omega, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 75 ∧ verseTotal .Greek v0_78 = 9702 := ⟨rfl, rfl⟩

/-- Philippians 3:20 (Pym 79, 9993). -/
def v0_79 : VerseOf .Greek := [
    [.Eta, .Mu, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 79 ∧ verseTotal .Greek v0_79 = 9993 := ⟨rfl, rfl⟩

/-- Philippians 3:21 (Pym 124, 19562). -/
def v0_80 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Mu, .Omicron, .Rho, .Phi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 124 ∧ verseTotal .Greek v0_80 = 19562 := ⟨rfl, rfl⟩

/-- Philippians 4:1 (Pym 80, 10616). -/
def v0_81 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Eta, .Tau, .Omicron, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 80 ∧ verseTotal .Greek v0_81 = 10616 := ⟨rfl, rfl⟩

/-- Philippians 4:2 (Pym 54, 7956). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Omicron, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Upsilon, .Chi, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 54 ∧ verseTotal .Greek v0_82 = 7956 := ⟨rfl, rfl⟩

/-- Philippians 4:3 (Pym 136, 18829). -/
def v0_83 : VerseOf .Greek := [
    [.Nu, .Alpha, .Iota],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Gamma, .Nu, .Eta, .Sigma, .Iota, .Epsilon],
    [.Sigma, .Upsilon, .Zeta, .Upsilon, .Gamma, .Epsilon],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Sigma, .Upsilon, .Nu, .Eta, .Theta, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omega, .Nu],
    [.Tau, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 136 ∧ verseTotal .Greek v0_83 = 18829 := ⟨rfl, rfl⟩

/-- Philippians 4:4 (Pym 36, 5309). -/
def v0_84 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Rho, .Omega],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 36 ∧ verseTotal .Greek v0_84 = 5309 := ⟨rfl, rfl⟩

/-- Philippians 4:5 (Pym 48, 7307). -/
def v0_85 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 48 ∧ verseTotal .Greek v0_85 = 7307 := ⟨rfl, rfl⟩

/-- Philippians 4:6 (Pym 94, 10969). -/
def v0_86 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Iota, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 94 ∧ verseTotal .Greek v0_86 = 10969 := ⟨rfl, rfl⟩

/-- Philippians 4:7 (Pym 89, 12710). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Phi, .Rho, .Omicron, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 89 ∧ verseTotal .Greek v0_87 = 12710 := ⟨rfl, rfl⟩

/-- Philippians 4:8 (Pym 111, 9148). -/
def v0_88 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron, .Sigma, .Alpha],
    [.Sigma, .Epsilon, .Mu, .Nu, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Alpha, .Gamma, .Nu, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Iota, .Lambda, .Eta],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Upsilon, .Phi, .Eta, .Mu, .Alpha],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 111 ∧ verseTotal .Greek v0_88 = 9148 := ⟨rfl, rfl⟩

/-- Philippians 4:9 (Pym 93, 7559). -/
def v0_89 : VerseOf .Greek := [
    [.Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 93 ∧ verseTotal .Greek v0_89 = 7559 := ⟨rfl, rfl⟩

/-- Philippians 4:10 (Pym 85, 9511). -/
def v0_90 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Theta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Eta, .Kappa, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 85 ∧ verseTotal .Greek v0_90 = 9511 := ⟨rfl, rfl⟩

/-- Philippians 4:11 (Pym 56, 6184). -/
def v0_91 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Rho, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 56 ∧ verseTotal .Greek v0_91 = 6184 := ⟨rfl, rfl⟩

/-- Philippians 4:12 (Pym 113, 7828). -/
def v0_92 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Mu, .Upsilon, .Eta, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 113 ∧ verseTotal .Greek v0_92 = 7828 := ⟨rfl, rfl⟩

/-- Philippians 4:13 (Pym 28, 5022). -/
def v0_93 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 28 ∧ verseTotal .Greek v0_93 = 5022 := ⟨rfl, rfl⟩

/-- Philippians 4:14 (Pym 45, 5847). -/
def v0_94 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 45 ∧ verseTotal .Greek v0_94 = 5847 := ⟨rfl, rfl⟩

/-- Philippians 4:15 (Pym 139, 12794). -/
def v0_95 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Eta, .Sigma, .Iota, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Delta, .Omicron, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Iota]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 139 ∧ verseTotal .Greek v0_95 = 12794 := ⟨rfl, rfl⟩

/-- Philippians 4:16 (Pym 55, 4082). -/
def v0_96 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 55 ∧ verseTotal .Greek v0_96 = 4082 := ⟨rfl, rfl⟩

/-- Philippians 4:17 (Pym 65, 7970). -/
def v0_97 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Mu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 65 ∧ verseTotal .Greek v0_97 = 7970 := ⟨rfl, rfl⟩

/-- Philippians 4:18 (Pym 105, 14731). -/
def v0_98 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Chi, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omega],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Omicron, .Delta, .Iota, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Sigma, .Mu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Omega, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon, .Kappa, .Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 105 ∧ verseTotal .Greek v0_98 = 14731 := ⟨rfl, rfl⟩

/-- Philippians 4:19 (Pym 70, 10457). -/
def v0_99 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 70 ∧ verseTotal .Greek v0_99 = 10457 := ⟨rfl, rfl⟩

/-- Philippians 4:20 (Pym 50, 8693). -/
def v0_100 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 50 ∧ verseTotal .Greek v0_100 = 8693 := ⟨rfl, rfl⟩

/-- Philippians 4:21 (Pym 62, 6852). -/
def v0_101 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 62 ∧ verseTotal .Greek v0_101 = 6852 := ⟨rfl, rfl⟩

/-- Philippians 4:22 (Pym 57, 4288). -/
def v0_102 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 57 ∧ verseTotal .Greek v0_102 = 4288 := ⟨rfl, rfl⟩

/-- Philippians 4:23 (Pym 47, 8609). -/
def v0_103 : VerseOf .Greek := [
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
theorem v0_103_pair : verseCount .Greek v0_103 = 47 ∧ verseTotal .Greek v0_103 = 8609 := ⟨rfl, rfl⟩
