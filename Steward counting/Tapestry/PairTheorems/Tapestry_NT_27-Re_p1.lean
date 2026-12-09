/-!
# The Tapestry — NT 27-Re, part 1 of 2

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


/-- Revelation 1:1 (Pym 137, 18825). -/
def v0_0 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Eta, .Mu, .Alpha, .Nu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 137 ∧ verseTotal .Greek v0_0 = 18825 := ⟨rfl, rfl⟩

/-- Revelation 1:2 (Pym 63, 7480). -/
def v0_1 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 63 ∧ verseTotal .Greek v0_1 = 7480 := ⟨rfl, rfl⟩

/-- Revelation 1:3 (Pym 102, 11212). -/
def v0_2 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 102 ∧ verseTotal .Greek v0_2 = 11212 := ⟨rfl, rfl⟩

/-- Revelation 1:4 (Pym 124, 14850). -/
def v0_3 : VerseOf .Greek := [
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Iota, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Omicron],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 124 ∧ verseTotal .Greek v0_3 = 14850 := ⟨rfl, rfl⟩

/-- Revelation 1:5 (Pym 138, 23393). -/
def v0_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 138 ∧ verseTotal .Greek v0_4 = 23393 := ⟨rfl, rfl⟩

/-- Revelation 1:6 (Pym 94, 12897). -/
def v0_5 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 94 ∧ verseTotal .Greek v0_5 = 12897 := ⟨rfl, rfl⟩

/-- Revelation 1:7 (Pym 119, 14062). -/
def v0_6 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Epsilon, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 119 ∧ verseTotal .Greek v0_6 = 14062 := ⟨rfl, rfl⟩

/-- Revelation 1:8 (Pym 69, 8395). -/
def v0_7 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Phi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 69 ∧ verseTotal .Greek v0_7 = 8395 := ⟨rfl, rfl⟩

/-- Revelation 1:9 (Pym 144, 16706). -/
def v0_8 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Eta, .Sigma, .Omega],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Alpha, .Tau, .Mu, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 144 ∧ verseTotal .Greek v0_8 = 16706 := ⟨rfl, rfl⟩

/-- Revelation 1:10 (Pym 74, 7790). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Alpha, .Kappa, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Omicron, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 74 ∧ verseTotal .Greek v0_9 = 7790 := ⟨rfl, rfl⟩

/-- Revelation 1:11 (Pym 156, 11412). -/
def v0_10 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Mu, .Upsilon, .Rho, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Gamma, .Alpha, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Upsilon, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 156 ∧ verseTotal .Greek v0_10 = 11412 := ⟨rfl, rfl⟩

/-- Revelation 1:12 (Pym 79, 9783). -/
def v0_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 79 ∧ verseTotal .Greek v0_11 = 9783 := ⟨rfl, rfl⟩

/-- Revelation 1:13 (Pym 96, 13094). -/
def v0_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Delta, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Delta, .Eta, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Nu, .Eta, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 96 ∧ verseTotal .Greek v0_12 = 13094 := ⟨rfl, rfl⟩

/-- Revelation 1:14 (Pym 79, 12267). -/
def v0_13 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Chi, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Chi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Phi, .Lambda, .Omicron, .Xi],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 79 ∧ verseTotal .Greek v0_13 = 12267 := ⟨rfl, rfl⟩

/-- Revelation 1:15 (Pym 84, 14810). -/
def v0_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Lambda, .Iota, .Beta, .Alpha, .Nu, .Omega],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Mu, .Iota, .Nu, .Omega],
    [.Pi, .Epsilon, .Pi, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 84 ∧ verseTotal .Greek v0_14 = 14810 := ⟨rfl, rfl⟩

/-- Revelation 1:16 (Pym 133, 17009). -/
def v0_15 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Delta, .Iota, .Sigma, .Tau, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Xi, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Psi, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 133 ∧ verseTotal .Greek v0_15 = 17009 := ⟨rfl, rfl⟩

/-- Revelation 1:17 (Pym 112, 13918). -/
def v0_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 112 ∧ verseTotal .Greek v0_16 = 13918 := ⟨rfl, rfl⟩

/-- Revelation 1:18 (Pym 94, 13289). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Omicron, .Upsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 94 ∧ verseTotal .Greek v0_17 = 13289 := ⟨rfl, rfl⟩

/-- Revelation 1:19 (Pym 51, 3764). -/
def v0_18 : VerseOf .Greek := [
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 51 ∧ verseTotal .Greek v0_18 = 3764 := ⟨rfl, rfl⟩

/-- Revelation 1:20 (Pym 151, 17896). -/
def v0_19 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 151 ∧ verseTotal .Greek v0_19 = 17896 := ⟨rfl, rfl⟩

/-- Revelation 2:1 (Pym 117, 20286). -/
def v0_20 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omega, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 117 ∧ verseTotal .Greek v0_20 = 20286 := ⟨rfl, rfl⟩

/-- Revelation 2:2 (Pym 140, 15793). -/
def v0_21 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 140 ∧ verseTotal .Greek v0_21 = 15793 := ⟨rfl, rfl⟩

/-- Revelation 2:3 (Pym 56, 4618). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Kappa, .Epsilon, .SigmaFinal]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 56 ∧ verseTotal .Greek v0_22 = 4618 := ⟨rfl, rfl⟩

/-- Revelation 2:4 (Pym 44, 6440). -/
def v0_23 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .SigmaFinal]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 44 ∧ verseTotal .Greek v0_23 = 6440 := ⟨rfl, rfl⟩

/-- Revelation 2:5 (Pym 127, 13999). -/
def v0_24 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Iota, .Nu, .Eta, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 127 ∧ verseTotal .Greek v0_24 = 13999 := ⟨rfl, rfl⟩

/-- Revelation 2:6 (Pym 51, 7643). -/
def v0_25 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Nu, .Iota, .Kappa, .Omicron, .Lambda, .Alpha, .Iota, .Tau, .Omega, .Nu],
    [.Alpha],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Mu, .Iota, .Sigma, .Omega]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 51 ∧ verseTotal .Greek v0_25 = 7643 := ⟨rfl, rfl⟩

/-- Revelation 2:7 (Pym 111, 20048). -/
def v0_26 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Nu, .Iota, .Kappa, .Omega, .Nu, .Tau, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Iota, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 111 ∧ verseTotal .Greek v0_26 = 20048 := ⟨rfl, rfl⟩

/-- Revelation 2:8 (Pym 88, 9671). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Mu, .Upsilon, .Rho, .Nu, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 88 ∧ verseTotal .Greek v0_27 = 9671 := ⟨rfl, rfl⟩

/-- Revelation 2:9 (Pym 126, 15271). -/
def v0_28 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Tau, .Omega, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 126 ∧ verseTotal .Greek v0_28 = 15271 := ⟨rfl, rfl⟩

/-- Revelation 2:10 (Pym 154, 17380). -/
def v0_29 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Alpha],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Epsilon],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Gamma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 154 ∧ verseTotal .Greek v0_29 = 17380 := ⟨rfl, rfl⟩

/-- Revelation 2:11 (Pym 85, 11569). -/
def v0_30 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 85 ∧ verseTotal .Greek v0_30 = 11569 := ⟨rfl, rfl⟩

/-- Revelation 2:12 (Pym 83, 9657). -/
def v0_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Gamma, .Alpha, .Mu, .Omega],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Sigma, .Tau, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Xi, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 83 ∧ verseTotal .Greek v0_31 = 9657 := ⟨rfl, rfl⟩

/-- Revelation 2:13 (Pym 161, 16734). -/
def v0_32 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 161 ∧ verseTotal .Greek v0_32 = 16734 := ⟨rfl, rfl⟩

/-- Revelation 2:14 (Pym 138, 15581). -/
def v0_33 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Beta, .Alpha, .Lambda, .Alpha, .Alpha, .Mu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Lambda, .Alpha, .Kappa],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 138 ∧ verseTotal .Greek v0_33 = 15581 := ⟨rfl, rfl⟩

/-- Revelation 2:15 (Pym 51, 8229). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Nu, .Iota, .Kappa, .Omicron, .Lambda, .Alpha, .Iota, .Tau, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 51 ∧ verseTotal .Greek v0_34 = 8229 := ⟨rfl, rfl⟩

/-- Revelation 2:16 (Pym 77, 10499). -/
def v0_35 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Eta, .Sigma, .Omega],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 77 ∧ verseTotal .Greek v0_35 = 10499 := ⟨rfl, rfl⟩

/-- Revelation 2:17 (Pym 167, 24581). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Nu, .Iota, .Kappa, .Omega, .Nu, .Tau, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Nu, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Psi, .Eta, .Phi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Eta, .Phi, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 167 ∧ verseTotal .Greek v0_36 = 24581 := ⟨rfl, rfl⟩

/-- Revelation 2:18 (Pym 129, 18391). -/
def v0_37 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Theta, .Upsilon, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Phi, .Lambda, .Omicron, .Gamma, .Alpha],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Lambda, .Iota, .Beta, .Alpha, .Nu, .Omega]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 129 ∧ verseTotal .Greek v0_37 = 18391 := ⟨rfl, rfl⟩

/-- Revelation 2:19 (Pym 105, 11213). -/
def v0_38 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 105 ∧ verseTotal .Greek v0_38 = 11213 := ⟨rfl, rfl⟩

/-- Revelation 2:20 (Pym 124, 13539). -/
def v0_39 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Iota, .Epsilon, .Zeta, .Alpha, .Beta, .Epsilon, .Lambda],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 124 ∧ verseTotal .Greek v0_39 = 13539 := ⟨rfl, rfl⟩

/-- Revelation 2:21 (Pym 68, 6456). -/
def v0_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 68 ∧ verseTotal .Greek v0_40 = 6456 := ⟨rfl, rfl⟩

/-- Revelation 2:22 (Pym 97, 12531). -/
def v0_41 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 97 ∧ verseTotal .Greek v0_41 = 12531 := ⟨rfl, rfl⟩

/-- Revelation 2:23 (Pym 125, 16385). -/
def v0_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Omega, .Nu],
    [.Nu, .Epsilon, .Phi, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 125 ∧ verseTotal .Greek v0_42 = 16385 := ⟨rfl, rfl⟩

/-- Revelation 2:24 (Pym 132, 17043). -/
def v0_43 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Theta, .Upsilon, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Theta, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Beta, .Alpha, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 132 ∧ verseTotal .Greek v0_43 = 17043 := ⟨rfl, rfl⟩

/-- Revelation 2:25 (Pym 30, 4188). -/
def v0_44 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Eta, .Xi, .Omega]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 30 ∧ verseTotal .Greek v0_44 = 4188 := ⟨rfl, rfl⟩

/-- Revelation 2:26 (Pym 64, 11286). -/
def v0_45 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 64 ∧ verseTotal .Greek v0_45 = 11286 := ⟨rfl, rfl⟩

/-- Revelation 2:27 (Pym 60, 6763). -/
def v0_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Alpha, .Beta, .Delta, .Omega],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Alpha],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Tau, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Iota, .Kappa, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Beta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 60 ∧ verseTotal .Greek v0_46 = 6763 := ⟨rfl, rfl⟩

/-- Revelation 2:28 (Pym 58, 10534). -/
def v0_47 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 58 ∧ verseTotal .Greek v0_47 = 10534 := ⟨rfl, rfl⟩

/-- Revelation 2:29 (Pym 45, 6311). -/
def v0_48 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 45 ∧ verseTotal .Greek v0_48 = 6311 := ⟨rfl, rfl⟩

/-- Revelation 3:1 (Pym 135, 15106). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Delta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Zeta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 135 ∧ verseTotal .Greek v0_49 = 15106 := ⟨rfl, rfl⟩

/-- Revelation 3:2 (Pym 96, 9851). -/
def v0_50 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Sigma, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha],
    [.Alpha],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Kappa, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 96 ∧ verseTotal .Greek v0_50 = 9851 := ⟨rfl, rfl⟩

/-- Revelation 3:3 (Pym 111, 12998). -/
def v0_51 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Eta, .Xi, .Omega],
    [.Omega, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Nu, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Eta, .Xi, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 111 ∧ verseTotal .Greek v0_51 = 12998 := ⟨rfl, rfl⟩

/-- Revelation 3:4 (Pym 102, 9505). -/
def v0_52 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Delta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Omicron, .Lambda, .Upsilon, .Nu, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 102 ∧ verseTotal .Greek v0_52 = 9505 := ⟨rfl, rfl⟩

/-- Revelation 3:5 (Pym 153, 21756). -/
def v0_53 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 153 ∧ verseTotal .Greek v0_53 = 21756 := ⟨rfl, rfl⟩

/-- Revelation 3:6 (Pym 45, 6311). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 45 ∧ verseTotal .Greek v0_54 = 6311 := ⟨rfl, rfl⟩

/-- Revelation 3:7 (Pym 133, 12501). -/
def v0_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 133 ∧ verseTotal .Greek v0_55 = 12501 := ⟨rfl, rfl⟩

/-- Revelation 3:8 (Pym 140, 15125). -/
def v0_56 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Eta, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 140 ∧ verseTotal .Greek v0_56 = 15125 := ⟨rfl, rfl⟩

/-- Revelation 3:9 (Pym 172, 24794). -/
def v0_57 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha],
    [.Sigma, .Epsilon]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 172 ∧ verseTotal .Greek v0_57 = 24794 := ⟨rfl, rfl⟩

/-- Revelation 3:10 (Pym 139, 17374). -/
def v0_58 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Sigma, .Epsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 139 ∧ verseTotal .Greek v0_58 = 17374 := ⟨rfl, rfl⟩

/-- Revelation 3:11 (Pym 50, 6088). -/
def v0_59 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 50 ∧ verseTotal .Greek v0_59 = 6088 := ⟨rfl, rfl⟩

/-- Revelation 3:12 (Pym 198, 26889). -/
def v0_60 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Omega],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 198 ∧ verseTotal .Greek v0_60 = 26889 := ⟨rfl, rfl⟩

/-- Revelation 3:13 (Pym 45, 6311). -/
def v0_61 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 45 ∧ verseTotal .Greek v0_61 = 6311 := ⟨rfl, rfl⟩

/-- Revelation 3:14 (Pym 101, 11101). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Alpha, .Omicron, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 101 ∧ verseTotal .Greek v0_62 = 11101 := ⟨rfl, rfl⟩

/-- Revelation 3:15 (Pym 59, 9755). -/
def v0_63 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Psi, .Upsilon, .Chi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Zeta, .Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Psi, .Upsilon, .Chi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Eta],
    [.Zeta, .Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 59 ∧ verseTotal .Greek v0_63 = 9755 := ⟨rfl, rfl⟩

/-- Revelation 3:16 (Pym 69, 11466). -/
def v0_64 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Lambda, .Iota, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Zeta, .Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Psi, .Upsilon, .Chi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Mu, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 69 ∧ verseTotal .Greek v0_64 = 11466 := ⟨rfl, rfl⟩

/-- Revelation 3:17 (Pym 121, 14169). -/
def v0_65 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Iota, .Pi, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 121 ∧ verseTotal .Greek v0_65 = 14169 := ⟨rfl, rfl⟩

/-- Revelation 3:18 (Pym 173, 20801). -/
def v0_66 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Chi, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Eta, .SigmaFinal]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 173 ∧ verseTotal .Greek v0_66 = 20801 := ⟨rfl, rfl⟩

/-- Revelation 3:19 (Pym 53, 7718). -/
def v0_67 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Phi, .Iota, .Lambda, .Omega],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omega],
    [.Zeta, .Eta, .Lambda, .Epsilon, .Upsilon, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Nu]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 53 ∧ verseTotal .Greek v0_67 = 7718 := ⟨rfl, rfl⟩

/-- Revelation 3:20 (Pym 127, 15285). -/
def v0_68 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Eta],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Eta, .Sigma, .Omega],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 127 ∧ verseTotal .Greek v0_68 = 15285 := ⟨rfl, rfl⟩

/-- Revelation 3:21 (Pym 93, 16237). -/
def v0_69 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu, .Iota, .Kappa, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 93 ∧ verseTotal .Greek v0_69 = 16237 := ⟨rfl, rfl⟩

/-- Revelation 3:22 (Pym 45, 6311). -/
def v0_70 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 45 ∧ verseTotal .Greek v0_70 = 6311 := ⟨rfl, rfl⟩

/-- Revelation 4:1 (Pym 137, 17496). -/
def v0_71 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Eta, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 137 ∧ verseTotal .Greek v0_71 = 17496 := ⟨rfl, rfl⟩

/-- Revelation 4:2 (Pym 77, 7889). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 77 ∧ verseTotal .Greek v0_72 = 7889 := ⟨rfl, rfl⟩

/-- Revelation 4:3 (Pym 91, 8139). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Iota, .Alpha, .Sigma, .Pi, .Iota, .Delta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Delta, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omicron, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Mu, .Alpha, .Rho, .Alpha, .Gamma, .Delta, .Iota, .Nu, .Omega]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 91 ∧ verseTotal .Greek v0_73 = 8139 := ⟨rfl, rfl⟩

/-- Revelation 4:4 (Pym 162, 18790). -/
def v0_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omicron, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 162 ∧ verseTotal .Greek v0_74 = 18790 := ⟨rfl, rfl⟩

/-- Revelation 4:5 (Pym 124, 12748). -/
def v0_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Alpha],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 124 ∧ verseTotal .Greek v0_75 = 12748 := ⟨rfl, rfl⟩

/-- Revelation 4:6 (Pym 127, 16546). -/
def v0_76 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Upsilon, .Alpha, .Lambda, .Iota, .Nu, .Eta],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Sigma, .Tau, .Alpha, .Lambda, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 127 ∧ verseTotal .Greek v0_76 = 16546 := ⟨rfl, rfl⟩

/-- Revelation 4:7 (Pym 131, 21318). -/
def v0_77 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Zeta, .Omega, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Zeta, .Omega, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Sigma, .Chi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Zeta, .Omega, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Zeta, .Omega, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Alpha, .Epsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omega]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 131 ∧ verseTotal .Greek v0_77 = 21318 := ⟨rfl, rfl⟩

/-- Revelation 4:8 (Pym 182, 21236). -/
def v0_78 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omicron, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho],
    [.Omicron],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 182 ∧ verseTotal .Greek v0_78 = 21236 := ⟨rfl, rfl⟩

/-- Revelation 4:9 (Pym 96, 17259). -/
def v0_79 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Tau, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 96 ∧ verseTotal .Greek v0_79 = 17259 := ⟨rfl, rfl⟩

/-- Revelation 4:10 (Pym 166, 25298). -/
def v0_80 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 166 ∧ verseTotal .Greek v0_80 = 25298 := ⟨rfl, rfl⟩

/-- Revelation 4:11 (Pym 117, 9612). -/
def v0_81 : VerseOf .Greek := [
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 117 ∧ verseTotal .Greek v0_81 = 9612 := ⟨rfl, rfl⟩

/-- Revelation 5:1 (Pym 107, 8770). -/
def v0_82 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 107 ∧ verseTotal .Greek v0_82 = 8770 := ⟨rfl, rfl⟩

/-- Revelation 5:2 (Pym 93, 9571). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 93 ∧ verseTotal .Greek v0_83 = 9571 := ⟨rfl, rfl⟩

/-- Revelation 5:3 (Pym 87, 10762). -/
def v0_84 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 87 ∧ verseTotal .Greek v0_84 = 10762 := ⟨rfl, rfl⟩

/-- Revelation 5:4 (Pym 68, 6016). -/
def v0_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 68 ∧ verseTotal .Greek v0_85 = 6016 := ⟨rfl, rfl⟩

/-- Revelation 5:5 (Pym 120, 12162). -/
def v0_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Epsilon, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Eta],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 120 ∧ verseTotal .Greek v0_86 = 12162 := ⟨rfl, rfl⟩

/-- Revelation 5:6 (Pym 173, 23500). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 173 ∧ verseTotal .Greek v0_87 = 23500 := ⟨rfl, rfl⟩

/-- Revelation 5:7 (Pym 53, 4522). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 53 ∧ verseTotal .Greek v0_88 = 4522 := ⟨rfl, rfl⟩

/-- Revelation 5:8 (Pym 165, 19313). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 165 ∧ verseTotal .Greek v0_89 = 19313 := ⟨rfl, rfl⟩

/-- Revelation 5:9 (Pym 154, 16785). -/
def v0_90 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omega, .Delta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 154 ∧ verseTotal .Greek v0_90 = 16785 := ⟨rfl, rfl⟩

/-- Revelation 5:10 (Pym 68, 7681). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 68 ∧ verseTotal .Greek v0_91 = 7681 := ⟨rfl, rfl⟩

/-- Revelation 5:11 (Pym 129, 19761). -/
def v0_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Omega, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 129 ∧ verseTotal .Greek v0_92 = 19761 := ⟨rfl, rfl⟩

/-- Revelation 5:12 (Pym 118, 10259). -/
def v0_93 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 118 ∧ verseTotal .Greek v0_93 = 10259 := ⟨rfl, rfl⟩

/-- Revelation 5:13 (Pym 187, 24733). -/
def v0_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Nu, .Iota, .Omega],
    [.Eta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Iota, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 187 ∧ verseTotal .Greek v0_94 = 24733 := ⟨rfl, rfl⟩

/-- Revelation 5:14 (Pym 62, 5148). -/
def v0_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 62 ∧ verseTotal .Greek v0_95 = 5148 := ⟨rfl, rfl⟩

/-- Revelation 6:1 (Pym 104, 15313). -/
def v0_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 104 ∧ verseTotal .Greek v0_96 = 15313 := ⟨rfl, rfl⟩

/-- Revelation 6:2 (Pym 102, 9735). -/
def v0_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Xi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Eta]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 102 ∧ verseTotal .Greek v0_97 = 9735 := ⟨rfl, rfl⟩

/-- Revelation 6:3 (Pym 69, 8992). -/
def v0_98 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 69 ∧ verseTotal .Greek v0_98 = 8992 := ⟨rfl, rfl⟩

/-- Revelation 6:4 (Pym 127, 12737). -/
def v0_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Phi, .Alpha, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 127 ∧ verseTotal .Greek v0_99 = 12737 := ⟨rfl, rfl⟩

/-- Revelation 6:5 (Pym 132, 15796). -/
def v0_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Zeta, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 132 ∧ verseTotal .Greek v0_100 = 15796 := ⟨rfl, rfl⟩

/-- Revelation 6:6 (Pym 126, 16893). -/
def v0_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Chi, .Omicron, .Iota, .Nu, .Iota, .Xi],
    [.Sigma, .Iota, .Tau, .Omicron, .Upsilon],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Theta, .Omega, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 126 ∧ verseTotal .Greek v0_101 = 16893 := ⟨rfl, rfl⟩

/-- Revelation 6:7 (Pym 74, 10791). -/
def v0_102 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 74 ∧ verseTotal .Greek v0_102 = 10791 := ⟨rfl, rfl⟩

/-- Revelation 6:8 (Pym 191, 21549). -/
def v0_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Chi, .Lambda, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Eta, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Lambda, .Iota, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Theta, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 191 ∧ verseTotal .Greek v0_103 = 21549 := ⟨rfl, rfl⟩

/-- Revelation 6:9 (Pym 122, 16004). -/
def v0_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Mu, .Pi, .Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 122 ∧ verseTotal .Greek v0_104 = 16004 := ⟨rfl, rfl⟩

/-- Revelation 6:10 (Pym 117, 12106). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 117 ∧ verseTotal .Greek v0_105 = 12106 := ⟨rfl, rfl⟩

/-- Revelation 6:11 (Pym 158, 19207). -/
def v0_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 158 ∧ verseTotal .Greek v0_106 = 19207 := ⟨rfl, rfl⟩

/-- Revelation 6:12 (Pym 122, 10081). -/
def v0_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Kappa, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Chi, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Omicron, .Lambda, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 122 ∧ verseTotal .Greek v0_107 = 10081 := ⟨rfl, rfl⟩

/-- Revelation 6:13 (Pym 90, 10625). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Eta],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Lambda, .Upsilon, .Nu, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 90 ∧ verseTotal .Greek v0_108 = 10625 := ⟨rfl, rfl⟩

/-- Revelation 6:14 (Pym 84, 10257). -/
def v0_109 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Omega, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Eta, .Sigma, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Iota, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 84 ∧ verseTotal .Greek v0_109 = 10257 := ⟨rfl, rfl⟩

/-- Revelation 6:15 (Pym 146, 15284). -/
def v0_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Epsilon, .Omega, .Nu]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 146 ∧ verseTotal .Greek v0_110 = 15284 := ⟨rfl, rfl⟩

/-- Revelation 6:16 (Pym 119, 13567). -/
def v0_111 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Upsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 119 ∧ verseTotal .Greek v0_111 = 13567 := ⟨rfl, rfl⟩

/-- Revelation 6:17 (Pym 55, 5065). -/
def v0_112 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 55 ∧ verseTotal .Greek v0_112 = 5065 := ⟨rfl, rfl⟩

/-- Revelation 7:1 (Pym 157, 17339). -/
def v0_113 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Nu, .Epsilon, .Eta],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 157 ∧ verseTotal .Greek v0_113 = 17339 := ⟨rfl, rfl⟩

/-- Revelation 7:2 (Pym 154, 12730). -/
def v0_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 154 ∧ verseTotal .Greek v0_114 = 12730 := ⟨rfl, rfl⟩

/-- Revelation 7:3 (Pym 104, 15719). -/
def v0_115 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Alpha],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 104 ∧ verseTotal .Greek v0_115 = 15719 := ⟨rfl, rfl⟩

/-- Revelation 7:4 (Pym 104, 12568). -/
def v0_116 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 104 ∧ verseTotal .Greek v0_116 = 12568 := ⟨rfl, rfl⟩

/-- Revelation 7:5 (Pym 90, 10888). -/
def v0_117 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Rho, .Omicron, .Upsilon, .Beta, .Eta, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Delta],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 90 ∧ verseTotal .Greek v0_117 = 10888 := ⟨rfl, rfl⟩

/-- Revelation 7:6 (Pym 82, 10025). -/
def v0_118 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Eta, .Rho],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Theta, .Alpha, .Lambda, .Iota, .Mu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Nu, .Alpha, .Sigma, .Sigma, .Eta],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 82 ∧ verseTotal .Greek v0_118 = 10025 := ⟨rfl, rfl⟩

/-- Revelation 7:7 (Pym 80, 11623). -/
def v0_119 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Sigma, .Alpha, .Chi, .Alpha, .Rho],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 80 ∧ verseTotal .Greek v0_119 = 11623 := ⟨rfl, rfl⟩

/-- Revelation 7:8 (Pym 97, 12811). -/
def v0_120 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Zeta, .Alpha, .Beta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Nu, .Iota, .Alpha, .Mu, .Iota, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 97 ∧ verseTotal .Greek v0_120 = 12811 := ⟨rfl, rfl⟩

/-- Revelation 7:9 (Pym 196, 26171). -/
def v0_121 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 196 ∧ verseTotal .Greek v0_121 = 26171 := ⟨rfl, rfl⟩

/-- Revelation 7:10 (Pym 76, 13535). -/
def v0_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Nu, .Iota, .Omega]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 76 ∧ verseTotal .Greek v0_122 = 13535 := ⟨rfl, rfl⟩

/-- Revelation 7:11 (Pym 140, 21447). -/
def v0_123 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 140 ∧ verseTotal .Greek v0_123 = 21447 := ⟨rfl, rfl⟩

/-- Revelation 7:12 (Pym 114, 14558). -/
def v0_124 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Eta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Iota, .Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 114 ∧ verseTotal .Greek v0_124 = 14558 := ⟨rfl, rfl⟩

/-- Revelation 7:13 (Pym 100, 9762). -/
def v0_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 100 ∧ verseTotal .Greek v0_125 = 9762 := ⟨rfl, rfl⟩

/-- Revelation 7:14 (Pym 142, 17057). -/
def v0_126 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Upsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Upsilon, .Nu, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 142 ∧ verseTotal .Greek v0_126 = 17057 := ⟨rfl, rfl⟩

/-- Revelation 7:15 (Pym 122, 17735). -/
def v0_127 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 122 ∧ verseTotal .Greek v0_127 = 17735 := ⟨rfl, rfl⟩

/-- Revelation 7:16 (Pym 69, 8043). -/
def v0_128 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Iota, .Psi, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Sigma, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 69 ∧ verseTotal .Greek v0_128 = 8043 := ⟨rfl, rfl⟩

/-- Revelation 7:17 (Pym 124, 15804). -/
def v0_129 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Delta, .Eta, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Pi, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 124 ∧ verseTotal .Greek v0_129 = 15804 := ⟨rfl, rfl⟩

/-- Revelation 8:1 (Pym 66, 7742). -/
def v0_130 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Iota, .Gamma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omega, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Omega, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 66 ∧ verseTotal .Greek v0_130 = 7742 := ⟨rfl, rfl⟩

/-- Revelation 8:2 (Pym 79, 7708). -/
def v0_131 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Epsilon, .SigmaFinal]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 79 ∧ verseTotal .Greek v0_131 = 7708 := ⟨rfl, rfl⟩

/-- Revelation 8:3 (Pym 173, 24601). -/
def v0_132 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Lambda, .Iota, .Beta, .Alpha, .Nu, .Omega, .Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 173 ∧ verseTotal .Greek v0_132 = 24601 := ⟨rfl, rfl⟩

/-- Revelation 8:4 (Pym 82, 12191). -/
def v0_133 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Omicron],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 82 ∧ verseTotal .Greek v0_133 = 12191 := ⟨rfl, rfl⟩

/-- Revelation 8:5 (Pym 136, 12794). -/
def v0_134 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Beta, .Alpha, .Nu, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 136 ∧ verseTotal .Greek v0_134 = 12794 := ⟨rfl, rfl⟩

/-- Revelation 8:6 (Pym 69, 7037). -/
def v0_135 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Alpha, .SigmaFinal],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 69 ∧ verseTotal .Greek v0_135 = 7037 := ⟨rfl, rfl⟩

/-- Revelation 8:7 (Pym 153, 15151). -/
def v0_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Chi, .Alpha, .Lambda, .Alpha, .Zeta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho],
    [.Mu, .Epsilon, .Mu, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Alpha, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Alpha, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Lambda, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Alpha, .Eta]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 153 ∧ verseTotal .Greek v0_136 = 15151 := ⟨rfl, rfl⟩

/-- Revelation 8:8 (Pym 107, 8509). -/
def v0_137 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 107 ∧ verseTotal .Greek v0_137 = 8509 := ⟨rfl, rfl⟩

/-- Revelation 8:9 (Pym 88, 13752). -/
def v0_138 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Epsilon, .Phi, .Theta, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 88 ∧ verseTotal .Greek v0_138 = 13752 := ⟨rfl, rfl⟩

/-- Revelation 8:10 (Pym 127, 14698). -/
def v0_139 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 127 ∧ verseTotal .Greek v0_139 = 14698 := ⟨rfl, rfl⟩

/-- Revelation 8:11 (Pym 126, 16492). -/
def v0_140 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Psi, .Iota, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Psi, .Iota, .Nu, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Kappa, .Rho, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 126 ∧ verseTotal .Greek v0_140 = 16492 := ⟨rfl, rfl⟩

/-- Revelation 8:12 (Pym 160, 19277). -/
def v0_141 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Gamma, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Nu, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Nu, .Upsilon, .Xi],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 160 ∧ verseTotal .Greek v0_141 = 19277 := ⟨rfl, rfl⟩

/-- Revelation 8:13 (Pym 169, 22883). -/
def v0_142 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Epsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Phi, .Omega, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 169 ∧ verseTotal .Greek v0_142 = 22883 := ⟨rfl, rfl⟩

/-- Revelation 9:1 (Pym 109, 12350). -/
def v0_143 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Omicron, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Kappa, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Rho, .Epsilon, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 109 ∧ verseTotal .Greek v0_143 = 12350 := ⟨rfl, rfl⟩

/-- Revelation 9:2 (Pym 120, 13332). -/
def v0_144 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Rho, .Epsilon, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Rho, .Epsilon, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Mu, .Iota, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Omicron, .Tau, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Eta, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Rho, .Epsilon, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 120 ∧ verseTotal .Greek v0_144 = 13332 := ⟨rfl, rfl⟩

/-- Revelation 9:3 (Pym 91, 8928). -/
def v0_145 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 91 ∧ verseTotal .Greek v0_145 = 8928 := ⟨rfl, rfl⟩

/-- Revelation 9:4 (Pym 137, 18648). -/
def v0_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Nu],
    [.Chi, .Lambda, .Omega, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 137 ∧ verseTotal .Greek v0_146 = 18648 := ⟨rfl, rfl⟩

/-- Revelation 9:5 (Pym 124, 13187). -/
def v0_147 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Alpha, .Iota, .Sigma, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 124 ∧ verseTotal .Greek v0_147 = 13187 := ⟨rfl, rfl⟩

/-- Revelation 9:6 (Pym 125, 12505). -/
def v0_148 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 125 ∧ verseTotal .Greek v0_148 = 12505 := ⟨rfl, rfl⟩

/-- Revelation 9:7 (Pym 134, 20880). -/
def v0_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Delta, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Iota, .Pi, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 134 ∧ verseTotal .Greek v0_149 = 20880 := ⟨rfl, rfl⟩

/-- Revelation 9:8 (Pym 60, 10447). -/
def v0_150 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Tau, .Rho, .Iota, .Chi, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Chi, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 60 ∧ verseTotal .Greek v0_150 = 10447 := ⟨rfl, rfl⟩

/-- Revelation 9:9 (Pym 99, 19421). -/
def v0_151 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Theta, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Theta, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Tau, .Omega, .Nu],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Rho, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 99 ∧ verseTotal .Greek v0_151 = 19421 := ⟨rfl, rfl⟩

/-- Revelation 9:10 (Pym 103, 12702). -/
def v0_152 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Nu, .Tau, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 103 ∧ verseTotal .Greek v0_152 = 12702 := ⟨rfl, rfl⟩

/-- Revelation 9:11 (Pym 97, 11672). -/
def v0_153 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Alpha, .Beta, .Alpha, .Delta, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Kappa, .Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Omega, .Nu]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 97 ∧ verseTotal .Greek v0_153 = 11672 := ⟨rfl, rfl⟩

/-- Revelation 9:12 (Pym 46, 4854). -/
def v0_154 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Iota, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 46 ∧ verseTotal .Greek v0_154 = 4854 := ⟨rfl, rfl⟩

/-- Revelation 9:13 (Pym 96, 14386). -/
def v0_155 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 96 ∧ verseTotal .Greek v0_155 = 14386 := ⟨rfl, rfl⟩

/-- Revelation 9:14 (Pym 100, 16708). -/
def v0_156 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Alpha],
    [.Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omega],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Tau, .Eta]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 100 ∧ verseTotal .Greek v0_156 = 16708 := ⟨rfl, rfl⟩

/-- Revelation 9:15 (Pym 113, 11534). -/
def v0_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 113 ∧ verseTotal .Greek v0_157 = 11534 := ⟨rfl, rfl⟩

/-- Revelation 9:16 (Pym 76, 10947). -/
def v0_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Delta, .Iota, .Sigma, .Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Omega, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 76 ∧ verseTotal .Greek v0_158 = 10947 := ⟨rfl, rfl⟩

/-- Revelation 9:17 (Pym 192, 26303). -/
def v0_159 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Pi, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Theta, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Alpha, .Kappa, .Iota, .Nu, .Theta, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omega, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 192 ∧ verseTotal .Greek v0_159 = 26303 := ⟨rfl, rfl⟩

/-- Revelation 9:18 (Pym 121, 21351). -/
def v0_160 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 121 ∧ verseTotal .Greek v0_160 = 21351 := ⟨rfl, rfl⟩

/-- Revelation 9:19 (Pym 121, 17238). -/
def v0_161 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha, .Iota],
    [.Omicron, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 121 ∧ verseTotal .Greek v0_161 = 17238 := ⟨rfl, rfl⟩

/-- Revelation 9:20 (Pym 232, 27438) — word-decomposed (long verse). -/
def v0_162_w0 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w1 : WordOf .Greek := [.Omicron, .Iota]
def v0_162_w2 : WordOf .Greek := [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota]
def v0_162_w3 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_162_w4 : WordOf .Greek := [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
def v0_162_w5 : WordOf .Greek := [.Omicron, .Iota]
def v0_162_w6 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_162_w7 : WordOf .Greek := [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu]
def v0_162_w8 : WordOf .Greek := [.Epsilon, .Nu]
def v0_162_w9 : WordOf .Greek := [.Tau, .Alpha, .Iota, .SigmaFinal]
def v0_162_w10 : WordOf .Greek := [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .Iota, .SigmaFinal]
def v0_162_w11 : WordOf .Greek := [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal]
def v0_162_w12 : WordOf .Greek := [.Omicron, .Upsilon, .Delta, .Epsilon]
def v0_162_w13 : WordOf .Greek := [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu]
def v0_162_w14 : WordOf .Greek := [.Epsilon, .Kappa]
def v0_162_w15 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_162_w16 : WordOf .Greek := [.Epsilon, .Rho, .Gamma, .Omega, .Nu]
def v0_162_w17 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_162_w18 : WordOf .Greek := [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu]
def v0_162_w19 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
def v0_162_w20 : WordOf .Greek := [.Iota, .Nu, .Alpha]
def v0_162_w21 : WordOf .Greek := [.Mu, .Eta]
def v0_162_w22 : WordOf .Greek := [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
def v0_162_w23 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w24 : WordOf .Greek := [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha]
def v0_162_w25 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w26 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w27 : WordOf .Greek := [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Alpha]
def v0_162_w28 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w29 : WordOf .Greek := [.Chi, .Rho, .Upsilon, .Sigma, .Alpha]
def v0_162_w30 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w31 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w32 : WordOf .Greek := [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Alpha]
def v0_162_w33 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w34 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w35 : WordOf .Greek := [.Chi, .Alpha, .Lambda, .Kappa, .Alpha]
def v0_162_w36 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w37 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w38 : WordOf .Greek := [.Lambda, .Iota, .Theta, .Iota, .Nu, .Alpha]
def v0_162_w39 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_162_w40 : WordOf .Greek := [.Tau, .Alpha]
def v0_162_w41 : WordOf .Greek := [.Xi, .Upsilon, .Lambda, .Iota, .Nu, .Alpha]
def v0_162_w42 : WordOf .Greek := [.Alpha]
def v0_162_w43 : WordOf .Greek := [.Omicron, .Upsilon, .Tau, .Epsilon]
def v0_162_w44 : WordOf .Greek := [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu]
def v0_162_w45 : WordOf .Greek := [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota]
def v0_162_w46 : WordOf .Greek := [.Omicron, .Upsilon, .Tau, .Epsilon]
def v0_162_w47 : WordOf .Greek := [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu]
def v0_162_w48 : WordOf .Greek := [.Omicron, .Upsilon, .Tau, .Epsilon]
def v0_162_w49 : WordOf .Greek := [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu]
def v0_162 : VerseOf .Greek := [v0_162_w0, v0_162_w1, v0_162_w2, v0_162_w3, v0_162_w4, v0_162_w5, v0_162_w6, v0_162_w7, v0_162_w8, v0_162_w9, v0_162_w10, v0_162_w11, v0_162_w12, v0_162_w13, v0_162_w14, v0_162_w15, v0_162_w16, v0_162_w17, v0_162_w18, v0_162_w19, v0_162_w20, v0_162_w21, v0_162_w22, v0_162_w23, v0_162_w24, v0_162_w25, v0_162_w26, v0_162_w27, v0_162_w28, v0_162_w29, v0_162_w30, v0_162_w31, v0_162_w32, v0_162_w33, v0_162_w34, v0_162_w35, v0_162_w36, v0_162_w37, v0_162_w38, v0_162_w39, v0_162_w40, v0_162_w41, v0_162_w42, v0_162_w43, v0_162_w44, v0_162_w45, v0_162_w46, v0_162_w47, v0_162_w48, v0_162_w49]
theorem v0_162_pair : verseCount .Greek v0_162 = 232 ∧ verseTotal .Greek v0_162 = 27438 := ⟨rfl, rfl⟩

/-- Revelation 9:21 (Pym 97, 18601). -/
def v0_163 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Mu, .Alpha, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Mu, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 97 ∧ verseTotal .Greek v0_163 = 18601 := ⟨rfl, rfl⟩

/-- Revelation 10:1 (Pym 152, 17248). -/
def v0_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Iota, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Tau, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 152 ∧ verseTotal .Greek v0_164 = 17248 := ⟨rfl, rfl⟩

/-- Revelation 10:2 (Pym 108, 11918). -/
def v0_165 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Alpha, .Rho, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Eta, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 108 ∧ verseTotal .Greek v0_165 = 11918 := ⟨rfl, rfl⟩

/-- Revelation 10:3 (Pym 84, 10069). -/
def v0_166 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Lambda, .Epsilon, .Omega, .Nu],
    [.Mu, .Upsilon, .Kappa, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Phi, .Omega, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 84 ∧ verseTotal .Greek v0_166 = 10069 := ⟨rfl, rfl⟩

/-- Revelation 10:4 (Pym 121, 11529). -/
def v0_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Omicron, .Nu],
    [.Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Psi, .Eta, .SigmaFinal]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 121 ∧ verseTotal .Greek v0_167 = 11529 := ⟨rfl, rfl⟩

/-- Revelation 10:5 (Pym 89, 8647). -/
def v0_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 89 ∧ verseTotal .Greek v0_168 = 8647 := ⟨rfl, rfl⟩

/-- Revelation 10:6 (Pym 133, 18794). -/
def v0_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 133 ∧ verseTotal .Greek v0_169 = 18794 := ⟨rfl, rfl⟩

/-- Revelation 10:7 (Pym 130, 16520). -/
def v0_170 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Eta],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 130 ∧ verseTotal .Greek v0_170 = 16520 := ⟨rfl, rfl⟩

/-- Revelation 10:8 (Pym 144, 16277). -/
def v0_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Epsilon],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Eta, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 144 ∧ verseTotal .Greek v0_171 = 16277 := ⟨rfl, rfl⟩

/-- Revelation 10:9 (Pym 141, 13557). -/
def v0_172 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Alpha, .Rho, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Lambda, .Alpha, .Beta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Alpha, .Gamma, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Kappa, .Rho, .Alpha, .Nu, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Lambda, .Upsilon, .Kappa, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Iota]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 141 ∧ verseTotal .Greek v0_172 = 13557 := ⟨rfl, rfl⟩

/-- Revelation 10:10 (Pym 124, 12761). -/
def v0_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Alpha, .Rho, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Iota],
    [.Gamma, .Lambda, .Upsilon, .Kappa, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Kappa, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 124 ∧ verseTotal .Greek v0_173 = 12761 := ⟨rfl, rfl⟩

/-- Revelation 10:11 (Pym 84, 6658). -/
def v0_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 84 ∧ verseTotal .Greek v0_174 = 6658 := ⟨rfl, rfl⟩

/-- Revelation 11:1 (Pym 108, 11898). -/
def v0_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Delta, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 108 ∧ verseTotal .Greek v0_175 = 11898 := ⟨rfl, rfl⟩

/-- Revelation 11:2 (Pym 125, 11928). -/
def v0_176 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 125 ∧ verseTotal .Greek v0_176 = 11928 := ⟨rfl, rfl⟩

/-- Revelation 11:3 (Pym 94, 10677). -/
def v0_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Alpha, .Kappa, .Kappa, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 94 ∧ verseTotal .Greek v0_177 = 10677 := ⟨rfl, rfl⟩

/-- Revelation 11:4 (Pym 67, 8659). -/
def v0_178 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 67 ∧ verseTotal .Greek v0_178 = 8659 := ⟨rfl, rfl⟩

/-- Revelation 11:5 (Pym 140, 17490). -/
def v0_179 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 140 ∧ verseTotal .Greek v0_179 = 17490 := ⟨rfl, rfl⟩

/-- Revelation 11:6 (Pym 176, 21109). -/
def v0_180 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Upsilon, .Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Rho, .Epsilon, .Chi, .Eta],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta],
    [.Omicron, .Sigma, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 176 ∧ verseTotal .Greek v0_180 = 21109 := ⟨rfl, rfl⟩

/-- Revelation 11:7 (Pym 120, 14263). -/
def v0_181 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 120 ∧ verseTotal .Greek v0_181 = 14263 := ⟨rfl, rfl⟩

/-- Revelation 11:8 (Pym 116, 16067). -/
def v0_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 116 ∧ verseTotal .Greek v0_182 = 16067 := ⟨rfl, rfl⟩

/-- Revelation 11:9 (Pym 121, 18477). -/
def v0_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Alpha]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 121 ∧ verseTotal .Greek v0_183 = 18477 := ⟨rfl, rfl⟩

/-- Revelation 11:10 (Pym 138, 15875). -/
def v0_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Rho, .Alpha],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 138 ∧ verseTotal .Greek v0_184 = 15875 := ⟨rfl, rfl⟩

/-- Revelation 11:11 (Pym 135, 16448). -/
def v0_185 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Sigma, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 135 ∧ verseTotal .Greek v0_185 = 16448 := ⟨rfl, rfl⟩

/-- Revelation 11:12 (Pym 123, 15267). -/
def v0_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 123 ∧ verseTotal .Greek v0_186 = 15267 := ⟨rfl, rfl⟩

/-- Revelation 11:13 (Pym 169, 19030). -/
def v0_187 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Epsilon, .Mu, .Phi, .Omicron, .Beta, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 169 ∧ verseTotal .Greek v0_187 = 19030 := ⟨rfl, rfl⟩

/-- Revelation 11:14 (Pym 46, 5516). -/
def v0_188 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 46 ∧ verseTotal .Greek v0_188 = 5516 := ⟨rfl, rfl⟩

/-- Revelation 11:15 (Pym 159, 21256). -/
def v0_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 159 ∧ verseTotal .Greek v0_189 = 21256 := ⟨rfl, rfl⟩

/-- Revelation 11:16 (Pym 117, 15584). -/
def v0_190 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 117 ∧ verseTotal .Greek v0_190 = 15584 := ⟨rfl, rfl⟩

/-- Revelation 11:17 (Pym 102, 11281). -/
def v0_191 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho],
    [.Omicron],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 102 ∧ verseTotal .Greek v0_191 = 11281 := ⟨rfl, rfl⟩

/-- Revelation 11:18 (Pym 210, 22004) — word-decomposed (long verse). -/
def v0_192_w0 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w1 : WordOf .Greek := [.Tau, .Alpha]
def v0_192_w2 : WordOf .Greek := [.Epsilon, .Theta, .Nu, .Eta]
def v0_192_w3 : WordOf .Greek := [.Omega, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
def v0_192_w4 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w5 : WordOf .Greek := [.Eta, .Lambda, .Theta, .Epsilon, .Nu]
def v0_192_w6 : WordOf .Greek := [.Eta]
def v0_192_w7 : WordOf .Greek := [.Omicron, .Rho, .Gamma, .Eta]
def v0_192_w8 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_192_w9 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w10 : WordOf .Greek := [.Omicron]
def v0_192_w11 : WordOf .Greek := [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal]
def v0_192_w12 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_192_w13 : WordOf .Greek := [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
def v0_192_w14 : WordOf .Greek := [.Kappa, .Rho, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota]
def v0_192_w15 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w16 : WordOf .Greek := [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota]
def v0_192_w17 : WordOf .Greek := [.Tau, .Omicron, .Nu]
def v0_192_w18 : WordOf .Greek := [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu]
def v0_192_w19 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v0_192_w20 : WordOf .Greek := [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal]
def v0_192_w21 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_192_w22 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v0_192_w23 : WordOf .Greek := [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal]
def v0_192_w24 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w25 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v0_192_w26 : WordOf .Greek := [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal]
def v0_192_w27 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w28 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v0_192_w29 : WordOf .Greek := [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
def v0_192_w30 : WordOf .Greek := [.Tau, .Omicron]
def v0_192_w31 : WordOf .Greek := [.Omicron, .Nu, .Omicron, .Mu, .Alpha]
def v0_192_w32 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_192_w33 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_192_w34 : WordOf .Greek := [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal]
def v0_192_w35 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w36 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_192_w37 : WordOf .Greek := [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
def v0_192_w38 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_192_w39 : WordOf .Greek := [.Delta, .Iota, .Alpha, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Alpha, .Iota]
def v0_192_w40 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_192_w41 : WordOf .Greek := [.Delta, .Iota, .Alpha, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
def v0_192_w42 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_192_w43 : WordOf .Greek := [.Gamma, .Eta, .Nu]
def v0_192 : VerseOf .Greek := [v0_192_w0, v0_192_w1, v0_192_w2, v0_192_w3, v0_192_w4, v0_192_w5, v0_192_w6, v0_192_w7, v0_192_w8, v0_192_w9, v0_192_w10, v0_192_w11, v0_192_w12, v0_192_w13, v0_192_w14, v0_192_w15, v0_192_w16, v0_192_w17, v0_192_w18, v0_192_w19, v0_192_w20, v0_192_w21, v0_192_w22, v0_192_w23, v0_192_w24, v0_192_w25, v0_192_w26, v0_192_w27, v0_192_w28, v0_192_w29, v0_192_w30, v0_192_w31, v0_192_w32, v0_192_w33, v0_192_w34, v0_192_w35, v0_192_w36, v0_192_w37, v0_192_w38, v0_192_w39, v0_192_w40, v0_192_w41, v0_192_w42, v0_192_w43]
theorem v0_192_pair : verseCount .Greek v0_192 = 210 ∧ verseTotal .Greek v0_192 = 22004 := ⟨rfl, rfl⟩

/-- Revelation 11:19 (Pym 137, 17092). -/
def v0_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Gamma, .Eta],
    [.Omicron],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Eta],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Alpha, .Zeta, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 137 ∧ verseTotal .Greek v0_193 = 17092 := ⟨rfl, rfl⟩

/-- Revelation 12:1 (Pym 125, 16747). -/
def v0_194 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Omega, .Phi, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 125 ∧ verseTotal .Greek v0_194 = 16747 := ⟨rfl, rfl⟩

/-- Revelation 12:2 (Pym 55, 4550). -/
def v0_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Omega, .Delta, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 55 ∧ verseTotal .Greek v0_195 = 4550 := ⟨rfl, rfl⟩

/-- Revelation 12:3 (Pym 114, 13523). -/
def v0_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Delta, .Iota, .Alpha, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 114 ∧ verseTotal .Greek v0_196 = 13523 := ⟨rfl, rfl⟩

/-- Revelation 12:4 (Pym 155, 19587). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Upsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Epsilon, .Kappa, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Alpha, .Gamma, .Eta]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 155 ∧ verseTotal .Greek v0_197 = 19587 := ⟨rfl, rfl⟩

/-- Revelation 12:5 (Pym 115, 9744). -/
def v0_198 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu],
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Rho, .Alpha, .Beta, .Delta, .Omega],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Pi, .Alpha, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 115 ∧ verseTotal .Greek v0_198 = 9744 := ⟨rfl, rfl⟩

/-- Revelation 12:6 (Pym 114, 11468). -/
def v0_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Tau, .Rho, .Epsilon, .Phi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 114 ∧ verseTotal .Greek v0_199 = 11468 := ⟨rfl, rfl⟩

/-- Revelation 12:7 (Pym 116, 11821). -/
def v0_200 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron],
    [.Mu, .Iota, .Chi, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 116 ∧ verseTotal .Greek v0_200 = 11821 := ⟨rfl, rfl⟩

/-- Revelation 12:8 (Pym 46, 8154). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 46 ∧ verseTotal .Greek v0_201 = 8154 := ⟨rfl, rfl⟩

/-- Revelation 12:9 (Pym 138, 11805). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Phi, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 138 ∧ verseTotal .Greek v0_202 = 11805 := ⟨rfl, rfl⟩

/-- Revelation 12:10 (Pym 198, 28103). -/
def v0_203 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omega, .Rho],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 198 ∧ verseTotal .Greek v0_203 = 28103 := ⟨rfl, rfl⟩

/-- Revelation 12:11 (Pym 108, 13796). -/
def v0_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 108 ∧ verseTotal .Greek v0_204 = 13796 := ⟨rfl, rfl⟩

/-- Revelation 12:12 (Pym 139, 14342). -/
def v0_205 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 139 ∧ verseTotal .Greek v0_205 = 14342 := ⟨rfl, rfl⟩

/-- Revelation 12:13 (Pym 72, 6058). -/
def v0_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 72 ∧ verseTotal .Greek v0_206 = 6058 := ⟨rfl, rfl⟩

/-- Revelation 12:14 (Pym 154, 17898). -/
def v0_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Epsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Tau, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 154 ∧ verseTotal .Greek v0_207 = 17898 := ⟨rfl, rfl⟩

/-- Revelation 12:15 (Pym 88, 12313). -/
def v0_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Omicron, .Phi, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 88 ∧ verseTotal .Greek v0_208 = 12313 := ⟨rfl, rfl⟩

/-- Revelation 12:16 (Pym 103, 9340). -/
def v0_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Omicron, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Iota, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 103 ∧ verseTotal .Greek v0_209 = 9340 := ⟨rfl, rfl⟩

/-- Revelation 12:17 (Pym 139, 18845). -/
def v0_210 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 139 ∧ verseTotal .Greek v0_210 = 18845 := ⟨rfl, rfl⟩

/-- Revelation 12:18 (Pym 31, 2365). -/
def v0_211 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 31 ∧ verseTotal .Greek v0_211 = 2365 := ⟨rfl, rfl⟩

/-- Revelation 13:1 (Pym 136, 12391). -/
def v0_212 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Delta, .Iota, .Alpha, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 136 ∧ verseTotal .Greek v0_212 = 12391 := ⟨rfl, rfl⟩

/-- Revelation 13:2 (Pym 154, 17687). -/
def v0_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Delta, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Rho, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 154 ∧ verseTotal .Greek v0_213 = 17687 := ⟨rfl, rfl⟩

/-- Revelation 13:3 (Pym 112, 13362). -/
def v0_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron, .Lambda, .Eta],
    [.Eta],
    [.Gamma, .Eta],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 112 ∧ verseTotal .Greek v0_214 = 13362 := ⟨rfl, rfl⟩

/-- Revelation 13:4 (Pym 128, 17484). -/
def v0_215 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Delta, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 128 ∧ verseTotal .Greek v0_215 = 17484 := ⟨rfl, rfl⟩

/-- Revelation 13:5 (Pym 88, 8701). -/
def v0_216 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 88 ∧ verseTotal .Greek v0_216 = 8701 := ⟨rfl, rfl⟩

/-- Revelation 13:6 (Pym 109, 14110). -/
def v0_217 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Sigma, .Kappa, .Eta, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 109 ∧ verseTotal .Greek v0_217 = 14110 := ⟨rfl, rfl⟩

/-- Revelation 13:7 (Pym 111, 12064). -/
def v0_218 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Phi, .Upsilon, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 111 ∧ verseTotal .Greek v0_218 = 12064 := ⟨rfl, rfl⟩

/-- Revelation 13:8 (Pym 133, 17461). -/
def v0_219 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 133 ∧ verseTotal .Greek v0_219 = 17461 := ⟨rfl, rfl⟩

/-- Revelation 13:9 (Pym 20, 3607). -/
def v0_220 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Omega]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 20 ∧ verseTotal .Greek v0_220 = 3607 := ⟨rfl, rfl⟩

/-- Revelation 13:10 (Pym 125, 14069). -/
def v0_221 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 125 ∧ verseTotal .Greek v0_221 = 14069 := ⟨rfl, rfl⟩

/-- Revelation 13:11 (Pym 79, 6368). -/
def v0_222 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Alpha, .Rho, .Nu, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Delta, .Rho, .Alpha, .Kappa, .Omega, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 79 ∧ verseTotal .Greek v0_222 = 6368 := ⟨rfl, rfl⟩

/-- Revelation 13:12 (Pym 156, 19184). -/
def v0_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Eta],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 156 ∧ verseTotal .Greek v0_223 = 19184 := ⟨rfl, rfl⟩

/-- Revelation 13:13 (Pym 83, 8465). -/
def v0_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho],
    [.Pi, .Omicron, .Iota, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 83 ∧ verseTotal .Greek v0_224 = 8465 := ⟨rfl, rfl⟩

/-- Revelation 13:14 (Pym 161, 17604). -/
def v0_225 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 161 ∧ verseTotal .Greek v0_225 = 17604 := ⟨rfl, rfl⟩

/-- Revelation 13:15 (Pym 131, 13749). -/
def v0_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Eta],
    [.Eta],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 131 ∧ verseTotal .Greek v0_226 = 13749 := ⟨rfl, rfl⟩

/-- Revelation 13:16 (Pym 166, 24858). -/
def v0_227 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 166 ∧ verseTotal .Greek v0_227 = 24858 := ⟨rfl, rfl⟩

/-- Revelation 13:17 (Pym 95, 11068). -/
def v0_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 95 ∧ verseTotal .Greek v0_228 = 11068 := ⟨rfl, rfl⟩

/-- Revelation 13:18 (Pym 108, 14180). -/
def v0_229 : VerseOf .Greek := [
    [.Omega, .Delta, .Epsilon],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Psi, .Eta, .Phi, .Iota, .Sigma, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omicron, .Iota],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 108 ∧ verseTotal .Greek v0_229 = 14180 := ⟨rfl, rfl⟩

/-- Revelation 14:1 (Pym 158, 20812). -/
def v0_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 158 ∧ verseTotal .Greek v0_230 = 20812 := ⟨rfl, rfl⟩

/-- Revelation 14:2 (Pym 127, 21346). -/
def v0_231 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Omega, .Delta, .Omega, .Nu],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 127 ∧ verseTotal .Greek v0_231 = 21346 := ⟨rfl, rfl⟩

/-- Revelation 14:3 (Pym 171, 22118). -/
def v0_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Omega, .Delta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Mu, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omega, .Delta, .Eta, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 171 ∧ verseTotal .Greek v0_232 = 22118 := ⟨rfl, rfl⟩

/-- Revelation 14:4 (Pym 143, 20208). -/
def v0_233 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Omicron, .Lambda, .Upsilon, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Nu, .Iota, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Nu, .Iota, .Omega]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 143 ∧ verseTotal .Greek v0_233 = 20208 := ⟨rfl, rfl⟩

/-- Revelation 14:5 (Pym 45, 7870). -/
def v0_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 45 ∧ verseTotal .Greek v0_234 = 7870 := ⟨rfl, rfl⟩

/-- Revelation 14:6 (Pym 143, 11514). -/
def v0_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 143 ∧ verseTotal .Greek v0_235 = 11514 := ⟨rfl, rfl⟩

/-- Revelation 14:7 (Pym 145, 17651). -/
def v0_236 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 145 ∧ verseTotal .Greek v0_236 = 17651 := ⟨rfl, rfl⟩

/-- Revelation 14:8 (Pym 120, 12036). -/
def v0_237 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Omicron, .Tau, .Iota, .Kappa, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 120 ∧ verseTotal .Greek v0_237 = 12036 := ⟨rfl, rfl⟩

/-- Revelation 14:9 (Pym 147, 16681). -/
def v0_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 147 ∧ verseTotal .Greek v0_238 = 16681 := ⟨rfl, rfl⟩

/-- Revelation 14:10 (Pym 153, 20753). -/
def v0_239 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Epsilon, .Rho, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omega],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 153 ∧ verseTotal .Greek v0_239 = 20753 := ⟨rfl, rfl⟩

/-- Revelation 14:11 (Pym 170, 19920). -/
def v0_240 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 170 ∧ verseTotal .Greek v0_240 = 19920 := ⟨rfl, rfl⟩

/-- Revelation 14:12 (Pym 69, 9765). -/
def v0_241 : VerseOf .Greek := [
    [.Omega, .Delta, .Epsilon],
    [.Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 69 ∧ verseTotal .Greek v0_241 = 9765 := ⟨rfl, rfl⟩

/-- Revelation 14:13 (Pym 161, 19836). -/
def v0_242 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 161 ∧ verseTotal .Greek v0_242 = 19836 := ⟨rfl, rfl⟩

/-- Revelation 14:14 (Pym 134, 15650). -/
def v0_243 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Xi, .Upsilon]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 134 ∧ verseTotal .Greek v0_243 = 15650 := ⟨rfl, rfl⟩

/-- Revelation 14:15 (Pym 146, 14659). -/
def v0_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Omicron],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 146 ∧ verseTotal .Greek v0_244 = 14659 := ⟨rfl, rfl⟩

/-- Revelation 14:16 (Pym 70, 4809). -/
def v0_245 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Eta]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 70 ∧ verseTotal .Greek v0_245 = 4809 := ⟨rfl, rfl⟩

/-- Revelation 14:17 (Pym 67, 8850). -/
def v0_246 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Xi, .Upsilon]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 67 ∧ verseTotal .Greek v0_246 = 8850 := ⟨rfl, rfl⟩

/-- Revelation 14:18 (Pym 192, 26325). -/
def v0_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Omega],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Xi, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Xi, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Upsilon, .Gamma, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Omicron, .Tau, .Rho, .Upsilon, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Phi, .Upsilon, .Lambda, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 192 ∧ verseTotal .Greek v0_247 = 26325 := ⟨rfl, rfl⟩

/-- Revelation 14:19 (Pym 112, 9863). -/
def v0_248 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Rho, .Epsilon, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Rho, .Upsilon, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Eta, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 112 ∧ verseTotal .Greek v0_248 = 9863 := ⟨rfl, rfl⟩

/-- Revelation 14:20 (Pym 102, 14575). -/
def v0_249 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Tau, .Eta, .Theta, .Eta],
    [.Eta],
    [.Lambda, .Eta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Eta, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Chi, .Alpha, .Lambda, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omega, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Omega, .Nu],
    [.Epsilon, .Xi, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 102 ∧ verseTotal .Greek v0_249 = 14575 := ⟨rfl, rfl⟩

/-- Revelation 15:1 (Pym 116, 13203). -/
def v0_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Theta, .Upsilon, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 116 ∧ verseTotal .Greek v0_250 = 13203 := ⟨rfl, rfl⟩

/-- Revelation 15:2 (Pym 168, 19713). -/
def v0_251 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Alpha, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Mu, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Iota, .Kappa, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Alpha, .Lambda, .Iota, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 168 ∧ verseTotal .Greek v0_251 = 19713 := ⟨rfl, rfl⟩

/-- Revelation 15:3 (Pym 160, 20488). -/
def v0_252 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omega, .Delta, .Eta, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omega, .Delta, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Omicron, .Delta, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 160 ∧ verseTotal .Greek v0_252 = 20488 := ⟨rfl, rfl⟩

/-- Revelation 15:4 (Pym 129, 15046). -/
def v0_253 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 129 ∧ verseTotal .Greek v0_253 = 15046 := ⟨rfl, rfl⟩

/-- Revelation 15:5 (Pym 62, 7850). -/
def v0_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Gamma, .Eta],
    [.Omicron],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 62 ∧ verseTotal .Greek v0_254 = 7850 := ⟨rfl, rfl⟩

/-- Revelation 15:6 (Pym 122, 11154). -/
def v0_255 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Delta, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Eta, .Theta, .Eta],
    [.Zeta, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 122 ∧ verseTotal .Greek v0_255 = 11154 := ⟨rfl, rfl⟩

/-- Revelation 15:7 (Pym 114, 20542). -/
def v0_256 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Zeta, .Omega, .Omega, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Phi, .Iota, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 114 ∧ verseTotal .Greek v0_256 = 20542 := ⟨rfl, rfl⟩

/-- Revelation 15:8 (Pym 135, 14644). -/
def v0_257 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Mu, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 135 ∧ verseTotal .Greek v0_257 = 14644 := ⟨rfl, rfl⟩

/-- Revelation 16:1 (Pym 108, 13066). -/
def v0_258 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Chi, .Epsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Phi, .Iota, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 108 ∧ verseTotal .Greek v0_258 = 13066 := ⟨rfl, rfl⟩

/-- Revelation 16:2 (Pym 158, 18811). -/
def v0_259 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 158 ∧ verseTotal .Greek v0_259 = 18811 := ⟨rfl, rfl⟩

/-- Revelation 16:3 (Pym 105, 11624). -/
def v0_260 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 105 ∧ verseTotal .Greek v0_260 = 11624 := ⟨rfl, rfl⟩

/-- Revelation 16:4 (Pym 80, 10335). -/
def v0_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 80 ∧ verseTotal .Greek v0_261 = 10335 := ⟨rfl, rfl⟩

/-- Revelation 16:5 (Pym 75, 9242). -/
def v0_262 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Nu],
    [.Omicron],
    [.Omicron, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 75 ∧ verseTotal .Greek v0_262 = 9242 := ⟨rfl, rfl⟩

/-- Revelation 16:6 (Pym 65, 6640). -/
def v0_263 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 65 ∧ verseTotal .Greek v0_263 = 6640 := ⟨rfl, rfl⟩

/-- Revelation 16:7 (Pym 87, 8210). -/
def v0_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 87 ∧ verseTotal .Greek v0_264 = 8210 := ⟨rfl, rfl⟩

/-- Revelation 16:8 (Pym 85, 10854). -/
def v0_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 85 ∧ verseTotal .Greek v0_265 = 10854 := ⟨rfl, rfl⟩

/-- Revelation 16:9 (Pym 134, 14708). -/
def v0_266 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Mu, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 134 ∧ verseTotal .Greek v0_266 = 14708 := ⟨rfl, rfl⟩

/-- Revelation 16:10 (Pym 123, 15818). -/
def v0_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Kappa, .Omicron, .Tau, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Sigma, .Omega, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 123 ∧ verseTotal .Greek v0_267 = 15818 := ⟨rfl, rfl⟩

/-- Revelation 16:11 (Pym 95, 15843). -/
def v0_268 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 95 ∧ verseTotal .Greek v0_268 = 15843 := ⟨rfl, rfl⟩

/-- Revelation 16:12 (Pym 131, 15883). -/
def v0_269 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 131 ∧ verseTotal .Greek v0_269 = 15883 := ⟨rfl, rfl⟩

/-- Revelation 16:13 (Pym 120, 16394). -/
def v0_270 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Omega, .SigmaFinal],
    [.Beta, .Alpha, .Tau, .Rho, .Alpha, .Chi, .Omicron, .Iota]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 120 ∧ verseTotal .Greek v0_270 = 16394 := ⟨rfl, rfl⟩

/-- Revelation 16:14 (Pym 154, 15862). -/
def v0_271 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omicron, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 154 ∧ verseTotal .Greek v0_271 = 15862 := ⟨rfl, rfl⟩

/-- Revelation 16:15 (Pym 107, 13542). -/
def v0_272 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 107 ∧ verseTotal .Greek v0_272 = 13542 := ⟨rfl, rfl⟩

/-- Revelation 16:16 (Pym 59, 6115). -/
def v0_273 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Alpha, .Rho, .Mu, .Alpha, .Gamma, .Epsilon, .Delta, .Omega, .Nu]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 59 ∧ verseTotal .Greek v0_273 = 6115 := ⟨rfl, rfl⟩

/-- Revelation 16:17 (Pym 97, 9446). -/
def v0_274 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Iota, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 97 ∧ verseTotal .Greek v0_274 = 9446 := ⟨rfl, rfl⟩

/-- Revelation 16:18 (Pym 128, 13364). -/
def v0_275 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .Lambda, .Iota, .Kappa, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 128 ∧ verseTotal .Greek v0_275 = 13364 := ⟨rfl, rfl⟩

/-- Revelation 16:19 (Pym 146, 16054). -/
def v0_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 146 ∧ verseTotal .Greek v0_276 = 16054 := ⟨rfl, rfl⟩

/-- Revelation 16:20 (Pym 36, 3861). -/
def v0_277 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Nu, .Eta, .Sigma, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Eta],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 36 ∧ verseTotal .Greek v0_277 = 3861 := ⟨rfl, rfl⟩

/-- Revelation 16:21 (Pym 149, 15523). -/
def v0_278 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Alpha, .Zeta, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Iota, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Alpha, .Zeta, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Pi, .Lambda, .Eta, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 149 ∧ verseTotal .Greek v0_278 = 15523 := ⟨rfl, rfl⟩

/-- Revelation 17:1 (Pym 139, 17212). -/
def v0_279 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Phi, .Iota, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 139 ∧ verseTotal .Greek v0_279 = 17212 := ⟨rfl, rfl⟩

/-- Revelation 17:2 (Pym 91, 8711). -/
def v0_280 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Theta],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 91 ∧ verseTotal .Greek v0_280 = 8711 := ⟨rfl, rfl⟩

/-- Revelation 17:3 (Pym 126, 8304). -/
def v0_281 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 126 ∧ verseTotal .Greek v0_281 = 8304 := ⟨rfl, rfl⟩

/-- Revelation 17:4 (Pym 169, 20502). -/
def v0_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Chi, .Rho, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Iota, .Mu, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Nu],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 169 ∧ verseTotal .Greek v0_282 = 20502 := ⟨rfl, rfl⟩

/-- Revelation 17:5 (Pym 97, 12205). -/
def v0_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 97 ∧ verseTotal .Greek v0_283 = 12205 := ⟨rfl, rfl⟩

/-- Revelation 17:6 (Pym 107, 13507). -/
def v0_284 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 107 ∧ verseTotal .Greek v0_284 = 13507 := ⟨rfl, rfl⟩

/-- Revelation 17:7 (Pym 134, 15294). -/
def v0_285 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Rho, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 134 ∧ verseTotal .Greek v0_285 = 15294 := ⟨rfl, rfl⟩

/-- Revelation 17:8 (Pym 219, 20009) — word-decomposed (long verse). -/
def v0_286_w0 : WordOf .Greek := [.Tau, .Omicron]
def v0_286_w1 : WordOf .Greek := [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu]
def v0_286_w2 : WordOf .Greek := [.Omicron]
def v0_286_w3 : WordOf .Greek := [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal]
def v0_286_w4 : WordOf .Greek := [.Eta, .Nu]
def v0_286_w5 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w6 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_286_w7 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
def v0_286_w8 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w9 : WordOf .Greek := [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota]
def v0_286_w10 : WordOf .Greek := [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu]
def v0_286_w11 : WordOf .Greek := [.Epsilon, .Kappa]
def v0_286_w12 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_286_w13 : WordOf .Greek := [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon]
def v0_286_w14 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w15 : WordOf .Greek := [.Epsilon, .Iota, .SigmaFinal]
def v0_286_w16 : WordOf .Greek := [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
def v0_286_w17 : WordOf .Greek := [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota]
def v0_286_w18 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w19 : WordOf .Greek := [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
def v0_286_w20 : WordOf .Greek := [.Omicron, .Iota]
def v0_286_w21 : WordOf .Greek := [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
def v0_286_w22 : WordOf .Greek := [.Epsilon, .Pi, .Iota]
def v0_286_w23 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_286_w24 : WordOf .Greek := [.Gamma, .Eta, .SigmaFinal]
def v0_286_w25 : WordOf .Greek := [.Omega, .Nu]
def v0_286_w26 : WordOf .Greek := [.Omicron, .Upsilon]
def v0_286_w27 : WordOf .Greek := [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota]
def v0_286_w28 : WordOf .Greek := [.Tau, .Omicron]
def v0_286_w29 : WordOf .Greek := [.Omicron, .Nu, .Omicron, .Mu, .Alpha]
def v0_286_w30 : WordOf .Greek := [.Epsilon, .Pi, .Iota]
def v0_286_w31 : WordOf .Greek := [.Tau, .Omicron]
def v0_286_w32 : WordOf .Greek := [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu]
def v0_286_w33 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_286_w34 : WordOf .Greek := [.Zeta, .Omega, .Eta, .SigmaFinal]
def v0_286_w35 : WordOf .Greek := [.Alpha, .Pi, .Omicron]
def v0_286_w36 : WordOf .Greek := [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal]
def v0_286_w37 : WordOf .Greek := [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
def v0_286_w38 : WordOf .Greek := [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Omega, .Nu]
def v0_286_w39 : WordOf .Greek := [.Tau, .Omicron]
def v0_286_w40 : WordOf .Greek := [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu]
def v0_286_w41 : WordOf .Greek := [.Omicron, .Tau, .Iota]
def v0_286_w42 : WordOf .Greek := [.Eta, .Nu]
def v0_286_w43 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w44 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_286_w45 : WordOf .Greek := [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
def v0_286_w46 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_286_w47 : WordOf .Greek := [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Alpha, .Iota]
def v0_286 : VerseOf .Greek := [v0_286_w0, v0_286_w1, v0_286_w2, v0_286_w3, v0_286_w4, v0_286_w5, v0_286_w6, v0_286_w7, v0_286_w8, v0_286_w9, v0_286_w10, v0_286_w11, v0_286_w12, v0_286_w13, v0_286_w14, v0_286_w15, v0_286_w16, v0_286_w17, v0_286_w18, v0_286_w19, v0_286_w20, v0_286_w21, v0_286_w22, v0_286_w23, v0_286_w24, v0_286_w25, v0_286_w26, v0_286_w27, v0_286_w28, v0_286_w29, v0_286_w30, v0_286_w31, v0_286_w32, v0_286_w33, v0_286_w34, v0_286_w35, v0_286_w36, v0_286_w37, v0_286_w38, v0_286_w39, v0_286_w40, v0_286_w41, v0_286_w42, v0_286_w43, v0_286_w44, v0_286_w45, v0_286_w46, v0_286_w47]
theorem v0_286_pair : verseCount .Greek v0_286 = 219 ∧ verseTotal .Greek v0_286 = 20009 := ⟨rfl, rfl⟩

/-- Revelation 17:9 (Pym 87, 9982). -/
def v0_287 : VerseOf .Greek := [
    [.Omega, .Delta, .Epsilon],
    [.Omicron],
    [.Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Rho, .Eta],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 87 ∧ verseTotal .Greek v0_287 = 9982 := ⟨rfl, rfl⟩

/-- Revelation 17:10 (Pym 68, 5257). -/
def v0_288 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 68 ∧ verseTotal .Greek v0_288 = 5257 := ⟨rfl, rfl⟩

/-- Revelation 17:11 (Pym 81, 7725). -/
def v0_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Gamma, .Delta, .Omicron, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 81 ∧ verseTotal .Greek v0_289 = 7725 := ⟨rfl, rfl⟩

/-- Revelation 17:12 (Pym 118, 10174). -/
def v0_290 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 118 ∧ verseTotal .Greek v0_290 = 10174 := ⟨rfl, rfl⟩

/-- Revelation 17:13 (Pym 66, 8935). -/
def v0_291 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Delta, .Iota, .Delta, .Omicron, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 66 ∧ verseTotal .Greek v0_291 = 8935 := ⟨rfl, rfl⟩

/-- Revelation 17:14 (Pym 132, 14475). -/
def v0_292 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu],
    [.Nu, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 132 ∧ verseTotal .Greek v0_292 = 14475 := ⟨rfl, rfl⟩

/-- Revelation 17:15 (Pym 73, 5146). -/
def v0_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Upsilon, .Delta, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Eta],
    [.Kappa, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 73 ∧ verseTotal .Greek v0_293 = 5146 := ⟨rfl, rfl⟩

/-- Revelation 17:16 (Pym 144, 13951). -/
def v0_294 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Eta, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Mu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 144 ∧ verseTotal .Greek v0_294 = 13951 := ⟨rfl, rfl⟩

/-- Revelation 17:17 (Pym 137, 16493). -/
def v0_295 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Theta, .Eta, .Rho, .Iota, .Omega],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 137 ∧ verseTotal .Greek v0_295 = 16493 := ⟨rfl, rfl⟩

/-- Revelation 17:18 (Pym 69, 6495). -/
def v0_296 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 69 ∧ verseTotal .Greek v0_296 = 6495 := ⟨rfl, rfl⟩

/-- Revelation 18:1 (Pym 100, 10409). -/
def v0_297 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Epsilon, .Phi, .Omega, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 100 ∧ verseTotal .Greek v0_297 = 10409 := ⟨rfl, rfl⟩

/-- Revelation 18:2 (Pym 192, 19541). -/
def v0_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Rho, .Nu, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Iota, .Sigma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 192 ∧ verseTotal .Greek v0_298 = 19541 := ⟨rfl, rfl⟩

/-- Revelation 18:3 (Pym 150, 18430). -/
def v0_299 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Rho, .Eta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 150 ∧ verseTotal .Greek v0_299 = 18430 := ⟨rfl, rfl⟩

/-- Revelation 18:4 (Pym 129, 15029). -/
def v0_300 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Beta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 129 ∧ verseTotal .Greek v0_300 = 15029 := ⟨rfl, rfl⟩

/-- Revelation 18:5 (Pym 79, 7669). -/
def v0_301 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 79 ∧ verseTotal .Greek v0_301 = 7669 := ⟨rfl, rfl⟩

/-- Revelation 18:6 (Pym 101, 13166). -/
def v0_302 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Pi, .Lambda, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Pi, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Omega],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Iota, .Pi, .Lambda, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 101 ∧ verseTotal .Greek v0_302 = 13166 := ⟨rfl, rfl⟩

/-- Revelation 18:7 (Pym 137, 12038). -/
def v0_303 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Rho, .Eta, .Nu, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Sigma, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Iota, .Delta, .Omega]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 137 ∧ verseTotal .Greek v0_303 = 12038 := ⟨rfl, rfl⟩

/-- Revelation 18:8 (Pym 118, 10998). -/
def v0_304 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 118 ∧ verseTotal .Greek v0_304 = 10998 := ⟨rfl, rfl⟩

/-- Revelation 18:9 (Pym 122, 15307). -/
def v0_305 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Eta, .Nu, .Iota, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 122 ∧ verseTotal .Greek v0_305 = 15307 := ⟨rfl, rfl⟩

/-- Revelation 18:10 (Pym 122, 13106). -/
def v0_306 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 122 ∧ verseTotal .Greek v0_306 = 13106 := ⟨rfl, rfl⟩

/-- Revelation 18:11 (Pym 82, 8020). -/
def v0_307 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Omicron, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 82 ∧ verseTotal .Greek v0_307 = 8020 := ⟨rfl, rfl⟩

/-- Revelation 18:12 (Pym 190, 20821). -/
def v0_308 : VerseOf .Greek := [
    [.Gamma, .Omicron, .Mu, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Upsilon],
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Rho, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Theta, .Upsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Phi, .Alpha, .Nu, .Tau, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Iota, .Mu, .Iota, .Omega, .Tau, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Mu, .Alpha, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 190 ∧ verseTotal .Greek v0_308 = 20821 := ⟨rfl, rfl⟩

/-- Revelation 18:13 (Pym 149, 14569). -/
def v0_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Iota, .Nu, .Nu, .Alpha, .Mu, .Omega, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Mu, .Iota, .Delta, .Alpha, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Tau, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Epsilon, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 149 ∧ verseTotal .Greek v0_309 = 14569 := ⟨rfl, rfl⟩

/-- Revelation 18:14 (Pym 112, 13619). -/
def v0_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Pi, .Omega, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Lambda, .Iota, .Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Alpha],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 112 ∧ verseTotal .Greek v0_310 = 13619 := ⟨rfl, rfl⟩

/-- Revelation 18:15 (Pym 107, 12340). -/
def v0_311 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 107 ∧ verseTotal .Greek v0_311 = 12340 := ⟨rfl, rfl⟩

/-- Revelation 18:16 (Pym 118, 12598). -/
def v0_312 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Eta],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Chi, .Rho, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Iota, .Mu, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Eta]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 118 ∧ verseTotal .Greek v0_312 = 12598 := ⟨rfl, rfl⟩

/-- Revelation 18:17 (Pym 123, 12333). -/
def v0_313 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Rho, .Eta, .Mu, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Beta, .Epsilon, .Rho, .Nu, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 123 ∧ verseTotal .Greek v0_313 = 12333 := ⟨rfl, rfl⟩

/-- Revelation 18:18 (Pym 75, 7965). -/
def v0_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 75 ∧ verseTotal .Greek v0_314 = 7965 := ⟨rfl, rfl⟩

/-- Revelation 18:19 (Pym 174, 17997). -/
def v0_315 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Chi, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Rho, .Eta, .Mu, .Omega, .Theta, .Eta]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 174 ∧ verseTotal .Greek v0_315 = 17997 := ⟨rfl, rfl⟩

/-- Revelation 18:20 (Pym 91, 9062). -/
def v0_316 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 91 ∧ verseTotal .Greek v0_316 = 9062 := ⟨rfl, rfl⟩

/-- Revelation 18:21 (Pym 129, 12369). -/
def v0_317 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Mu, .Upsilon, .Lambda, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Rho, .Mu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 129 ∧ verseTotal .Greek v0_317 = 12369 := ⟨rfl, rfl⟩

/-- Revelation 18:22 (Pym 142, 19339). -/
def v0_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Omega, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Chi, .Nu, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Chi, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 142 ∧ verseTotal .Greek v0_318 = 19339 := ⟨rfl, rfl⟩

/-- Revelation 18:23 (Pym 148, 17487). -/
def v0_319 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .SigmaFinal],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Alpha, .Rho, .Mu, .Alpha, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 148 ∧ verseTotal .Greek v0_319 = 17487 := ⟨rfl, rfl⟩

/-- Revelation 18:24 (Pym 66, 9107). -/
def v0_320 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Phi, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 66 ∧ verseTotal .Greek v0_320 = 9107 := ⟨rfl, rfl⟩

/-- Revelation 19:1 (Pym 105, 15403). -/
def v0_321 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .Iota, .Alpha],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 105 ∧ verseTotal .Greek v0_321 = 15403 := ⟨rfl, rfl⟩

/-- Revelation 19:2 (Pym 144, 13767). -/
def v0_322 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Theta, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 144 ∧ verseTotal .Greek v0_322 = 13767 := ⟨rfl, rfl⟩

/-- Revelation 19:3 (Pym 73, 8408). -/
def v0_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 73 ∧ verseTotal .Greek v0_323 = 8408 := ⟨rfl, rfl⟩

/-- Revelation 19:4 (Pym 114, 13805). -/
def v0_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .Iota, .Alpha]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 114 ∧ verseTotal .Greek v0_324 = 13805 := ⟨rfl, rfl⟩

/-- Revelation 19:5 (Pym 108, 12298). -/
def v0_325 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Iota, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Iota]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 108 ∧ verseTotal .Greek v0_325 = 12298 := ⟨rfl, rfl⟩

/-- Revelation 19:6 (Pym 127, 22235). -/
def v0_326 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .Iota, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 127 ∧ verseTotal .Greek v0_326 = 22235 := ⟨rfl, rfl⟩

/-- Revelation 19:7 (Pym 94, 11237). -/
def v0_327 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 94 ∧ verseTotal .Greek v0_327 = 11237 := ⟨rfl, rfl⟩

/-- Revelation 19:8 (Pym 86, 8571). -/
def v0_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Iota, .Nu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 86 ∧ verseTotal .Greek v0_328 = 8571 := ⟨rfl, rfl⟩

/-- Revelation 19:9 (Pym 109, 8291). -/
def v0_329 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 109 ∧ verseTotal .Greek v0_329 = 8291 := ⟨rfl, rfl⟩

/-- Revelation 19:10 (Pym 179, 25949). -/
def v0_330 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Rho, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 179 ∧ verseTotal .Greek v0_330 = 25949 := ⟨rfl, rfl⟩

/-- Revelation 19:11 (Pym 124, 8982). -/
def v0_331 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Eta, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Epsilon, .Iota]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 124 ∧ verseTotal .Greek v0_331 = 8982 := ⟨rfl, rfl⟩

/-- Revelation 19:12 (Pym 102, 10334). -/
def v0_332 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Lambda, .Omicron, .Xi],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Delta, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 102 ∧ verseTotal .Greek v0_332 = 10334 := ⟨rfl, rfl⟩

/-- Revelation 19:13 (Pym 76, 5640). -/
def v0_333 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Epsilon, .Beta, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Beta, .Epsilon, .Beta, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 76 ∧ verseTotal .Greek v0_333 = 5640 := ⟨rfl, rfl⟩

/-- Revelation 19:14 (Pym 88, 11121). -/
def v0_334 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Phi],
    [.Iota, .Pi, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Delta, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Beta, .Upsilon, .Sigma, .Sigma, .Iota, .Nu, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 88 ∧ verseTotal .Greek v0_334 = 11121 := ⟨rfl, rfl⟩

/-- Revelation 19:15 (Pym 168, 19912). -/
def v0_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Omicron, .Xi, .Epsilon, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Alpha, .Beta, .Delta, .Omega],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Eta, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omicron, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 168 ∧ verseTotal .Greek v0_335 = 19912 := ⟨rfl, rfl⟩

/-- Revelation 19:16 (Pym 85, 8337). -/
def v0_336 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Eta, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega, .Nu]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 85 ∧ verseTotal .Greek v0_336 = 8337 := ⟨rfl, rfl⟩

/-- Revelation 19:17 (Pym 140, 15482). -/
def v0_337 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Eta, .Lambda, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Nu, .Epsilon, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 140 ∧ verseTotal .Greek v0_337 = 15482 := ⟨rfl, rfl⟩

/-- Revelation 19:18 (Pym 147, 20277). -/
def v0_338 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .Nu]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 147 ∧ verseTotal .Greek v0_338 = 20277 := ⟨rfl, rfl⟩

/-- Revelation 19:19 (Pym 138, 15856). -/
def v0_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 138 ∧ verseTotal .Greek v0_339 = 15856 := ⟨rfl, rfl⟩

/-- Revelation 19:20 (Pym 206, 24321) — word-decomposed (long verse). -/
def v0_340_w0 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_340_w1 : WordOf .Greek := [.Epsilon, .Pi, .Iota, .Alpha, .Sigma, .Theta, .Eta]
def v0_340_w2 : WordOf .Greek := [.Tau, .Omicron]
def v0_340_w3 : WordOf .Greek := [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu]
def v0_340_w4 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_340_w5 : WordOf .Greek := [.Mu, .Epsilon, .Tau]
def v0_340_w6 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_340_w7 : WordOf .Greek := [.Omicron]
def v0_340_w8 : WordOf .Greek := [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal]
def v0_340_w9 : WordOf .Greek := [.Omicron]
def v0_340_w10 : WordOf .Greek := [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal]
def v0_340_w11 : WordOf .Greek := [.Tau, .Alpha]
def v0_340_w12 : WordOf .Greek := [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha]
def v0_340_w13 : WordOf .Greek := [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu]
def v0_340_w14 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_340_w15 : WordOf .Greek := [.Epsilon, .Nu]
def v0_340_w16 : WordOf .Greek := [.Omicron, .Iota, .SigmaFinal]
def v0_340_w17 : WordOf .Greek := [.Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
def v0_340_w18 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_340_w19 : WordOf .Greek := [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
def v0_340_w20 : WordOf .Greek := [.Tau, .Omicron]
def v0_340_w21 : WordOf .Greek := [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha]
def v0_340_w22 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_340_w23 : WordOf .Greek := [.Theta, .Eta, .Rho, .Iota, .Omicron, .Upsilon]
def v0_340_w24 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_340_w25 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_340_w26 : WordOf .Greek := [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
def v0_340_w27 : WordOf .Greek := [.Tau, .Eta]
def v0_340_w28 : WordOf .Greek := [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Iota]
def v0_340_w29 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_340_w30 : WordOf .Greek := [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal]
def v0_340_w31 : WordOf .Greek := [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
def v0_340_w32 : WordOf .Greek := [.Omicron, .Iota]
def v0_340_w33 : WordOf .Greek := [.Delta, .Upsilon, .Omicron]
def v0_340_w34 : WordOf .Greek := [.Epsilon, .Iota, .SigmaFinal]
def v0_340_w35 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_340_w36 : WordOf .Greek := [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu]
def v0_340_w37 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_340_w38 : WordOf .Greek := [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
def v0_340_w39 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_340_w40 : WordOf .Greek := [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal]
def v0_340_w41 : WordOf .Greek := [.Epsilon, .Nu]
def v0_340_w42 : WordOf .Greek := [.Theta, .Epsilon, .Iota, .Omega]
def v0_340 : VerseOf .Greek := [v0_340_w0, v0_340_w1, v0_340_w2, v0_340_w3, v0_340_w4, v0_340_w5, v0_340_w6, v0_340_w7, v0_340_w8, v0_340_w9, v0_340_w10, v0_340_w11, v0_340_w12, v0_340_w13, v0_340_w14, v0_340_w15, v0_340_w16, v0_340_w17, v0_340_w18, v0_340_w19, v0_340_w20, v0_340_w21, v0_340_w22, v0_340_w23, v0_340_w24, v0_340_w25, v0_340_w26, v0_340_w27, v0_340_w28, v0_340_w29, v0_340_w30, v0_340_w31, v0_340_w32, v0_340_w33, v0_340_w34, v0_340_w35, v0_340_w36, v0_340_w37, v0_340_w38, v0_340_w39, v0_340_w40, v0_340_w41, v0_340_w42]
theorem v0_340_pair : verseCount .Greek v0_340 = 206 ∧ verseTotal .Greek v0_340 = 24321 := ⟨rfl, rfl⟩

/-- Revelation 19:21 (Pym 129, 15742). -/
def v0_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Nu, .Epsilon, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 129 ∧ verseTotal .Greek v0_341 = 15742 := ⟨rfl, rfl⟩

/-- Revelation 20:1 (Pym 95, 9503). -/
def v0_342 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 95 ∧ verseTotal .Greek v0_342 = 9503 := ⟨rfl, rfl⟩

/-- Revelation 20:2 (Pym 84, 7752). -/
def v0_343 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Omicron, .Phi, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 84 ∧ verseTotal .Greek v0_343 = 7752 := ⟨rfl, rfl⟩

/-- Revelation 20:3 (Pym 139, 13642). -/
def v0_344 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Eta],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Lambda, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 139 ∧ verseTotal .Greek v0_344 = 13642 := ⟨rfl, rfl⟩

/-- Revelation 20:4 (Pym 269, 29564) — word-decomposed (long verse). -/
def v0_345_w0 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w1 : WordOf .Greek := [.Epsilon, .Iota, .Delta, .Omicron, .Nu]
def v0_345_w2 : WordOf .Greek := [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal]
def v0_345_w3 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w4 : WordOf .Greek := [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu]
def v0_345_w5 : WordOf .Greek := [.Epsilon, .Pi]
def v0_345_w6 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
def v0_345_w7 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w8 : WordOf .Greek := [.Kappa, .Rho, .Iota, .Mu, .Alpha]
def v0_345_w9 : WordOf .Greek := [.Epsilon, .Delta, .Omicron, .Theta, .Eta]
def v0_345_w10 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
def v0_345_w11 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w12 : WordOf .Greek := [.Tau, .Alpha, .SigmaFinal]
def v0_345_w13 : WordOf .Greek := [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal]
def v0_345_w14 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v0_345_w15 : WordOf .Greek := [.Pi, .Epsilon, .Pi, .Epsilon, .Lambda, .Epsilon, .Kappa, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu]
def v0_345_w16 : WordOf .Greek := [.Delta, .Iota, .Alpha]
def v0_345_w17 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_345_w18 : WordOf .Greek := [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu]
def v0_345_w19 : WordOf .Greek := [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
def v0_345_w20 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w21 : WordOf .Greek := [.Delta, .Iota, .Alpha]
def v0_345_w22 : WordOf .Greek := [.Tau, .Omicron, .Nu]
def v0_345_w23 : WordOf .Greek := [.Lambda, .Omicron, .Gamma, .Omicron, .Nu]
def v0_345_w24 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_345_w25 : WordOf .Greek := [.Theta, .Epsilon, .Omicron, .Upsilon]
def v0_345_w26 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w27 : WordOf .Greek := [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal]
def v0_345_w28 : WordOf .Greek := [.Omicron, .Upsilon]
def v0_345_w29 : WordOf .Greek := [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu]
def v0_345_w30 : WordOf .Greek := [.Tau, .Omicron]
def v0_345_w31 : WordOf .Greek := [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu]
def v0_345_w32 : WordOf .Greek := [.Omicron, .Upsilon, .Delta, .Epsilon]
def v0_345_w33 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_345_w34 : WordOf .Greek := [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha]
def v0_345_w35 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_345_w36 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w37 : WordOf .Greek := [.Omicron, .Upsilon, .Kappa]
def v0_345_w38 : WordOf .Greek := [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
def v0_345_w39 : WordOf .Greek := [.Tau, .Omicron]
def v0_345_w40 : WordOf .Greek := [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha]
def v0_345_w41 : WordOf .Greek := [.Epsilon, .Pi, .Iota]
def v0_345_w42 : WordOf .Greek := [.Tau, .Omicron]
def v0_345_w43 : WordOf .Greek := [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omicron, .Nu]
def v0_345_w44 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w45 : WordOf .Greek := [.Epsilon, .Pi, .Iota]
def v0_345_w46 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_345_w47 : WordOf .Greek := [.Chi, .Epsilon, .Iota, .Rho, .Alpha]
def v0_345_w48 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
def v0_345_w49 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w50 : WordOf .Greek := [.Epsilon, .Zeta, .Eta, .Sigma, .Alpha, .Nu]
def v0_345_w51 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_345_w52 : WordOf .Greek := [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu]
def v0_345_w53 : WordOf .Greek := [.Mu, .Epsilon, .Tau, .Alpha]
def v0_345_w54 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_345_w55 : WordOf .Greek := [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
def v0_345_w56 : WordOf .Greek := [.Chi, .Iota, .Lambda, .Iota, .Alpha]
def v0_345_w57 : WordOf .Greek := [.Epsilon, .Tau, .Eta]
def v0_345 : VerseOf .Greek := [v0_345_w0, v0_345_w1, v0_345_w2, v0_345_w3, v0_345_w4, v0_345_w5, v0_345_w6, v0_345_w7, v0_345_w8, v0_345_w9, v0_345_w10, v0_345_w11, v0_345_w12, v0_345_w13, v0_345_w14, v0_345_w15, v0_345_w16, v0_345_w17, v0_345_w18, v0_345_w19, v0_345_w20, v0_345_w21, v0_345_w22, v0_345_w23, v0_345_w24, v0_345_w25, v0_345_w26, v0_345_w27, v0_345_w28, v0_345_w29, v0_345_w30, v0_345_w31, v0_345_w32, v0_345_w33, v0_345_w34, v0_345_w35, v0_345_w36, v0_345_w37, v0_345_w38, v0_345_w39, v0_345_w40, v0_345_w41, v0_345_w42, v0_345_w43, v0_345_w44, v0_345_w45, v0_345_w46, v0_345_w47, v0_345_w48, v0_345_w49, v0_345_w50, v0_345_w51, v0_345_w52, v0_345_w53, v0_345_w54, v0_345_w55, v0_345_w56, v0_345_w57]
theorem v0_345_pair : verseCount .Greek v0_345 = 269 ∧ verseTotal .Greek v0_345 = 29564 := ⟨rfl, rfl⟩

/-- Revelation 20:5 (Pym 67, 8795). -/
def v0_346 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 67 ∧ verseTotal .Greek v0_346 = 8795 := ⟨rfl, rfl⟩

/-- Revelation 20:6 (Pym 154, 19981). -/
def v0_347 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 154 ∧ verseTotal .Greek v0_347 = 19981 := ⟨rfl, rfl⟩

/-- Revelation 20:7 (Pym 58, 6923). -/
def v0_348 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Eta],
    [.Tau, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Tau, .Eta],
    [.Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 58 ∧ verseTotal .Greek v0_348 = 6923 := ⟨rfl, rfl⟩

/-- Revelation 20:8 (Pym 134, 16076). -/
def v0_349 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Sigma, .Iota],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Omega, .Gamma],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Gamma, .Omega, .Gamma],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu],
    [.Omega, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Eta],
    [.Alpha, .Mu, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 134 ∧ verseTotal .Greek v0_349 = 16076 := ⟨rfl, rfl⟩

/-- Revelation 20:9 (Pym 128, 12493). -/
def v0_350 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Upsilon, .Kappa, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Pi, .Upsilon, .Rho],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 128 ∧ verseTotal .Greek v0_350 = 12493 := ⟨rfl, rfl⟩

/-- Revelation 20:10 (Pym 146, 17398). -/
def v0_351 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 146 ∧ verseTotal .Greek v0_351 = 17398 := ⟨rfl, rfl⟩

/-- Revelation 20:11 (Pym 106, 11647). -/
def v0_352 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 106 ∧ verseTotal .Greek v0_352 = 11647 := ⟨rfl, rfl⟩

/-- Revelation 20:12 (Pym 186, 20519). -/
def v0_353 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Alpha],
    [.Eta, .Nu, .Omicron, .Iota, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Eta, .Nu, .Omicron, .Iota, .Chi, .Theta, .Eta],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 186 ∧ verseTotal .Greek v0_353 = 20519 := ⟨rfl, rfl⟩

/-- Revelation 20:13 (Pym 120, 14174). -/
def v0_354 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 120 ∧ verseTotal .Greek v0_354 = 14174 := ⟨rfl, rfl⟩

/-- Revelation 20:14 (Pym 89, 8966). -/
def v0_355 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Lambda, .Iota, .Mu, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 89 ∧ verseTotal .Greek v0_355 = 8966 := ⟨rfl, rfl⟩

/-- Revelation 20:15 (Pym 70, 7843). -/
def v0_356 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 70 ∧ verseTotal .Greek v0_356 = 7843 := ⟨rfl, rfl⟩

/-- Revelation 21:1 (Pym 90, 7326). -/
def v0_357 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Gamma, .Eta],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 90 ∧ verseTotal .Greek v0_357 = 7326 := ⟨rfl, rfl⟩

/-- Revelation 21:2 (Pym 119, 12111). -/
def v0_358 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 119 ∧ verseTotal .Greek v0_358 = 12111 := ⟨rfl, rfl⟩

/-- Revelation 21:3 (Pym 141, 20121). -/
def v0_359 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 141 ∧ verseTotal .Greek v0_359 = 20121 := ⟨rfl, rfl⟩

/-- Revelation 21:4 (Pym 116, 14735). -/
def v0_360 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Alpha, .Nu]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 116 ∧ verseTotal .Greek v0_360 = 14735 := ⟨rfl, rfl⟩

/-- Revelation 21:5 (Pym 97, 8501). -/
def v0_361 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 97 ∧ verseTotal .Greek v0_361 = 8501 := ⟨rfl, rfl⟩

/-- Revelation 21:6 (Pym 96, 15763). -/
def v0_362 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Phi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omega],
    [.Eta],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omega],
    [.Delta, .Iota, .Psi, .Omega, .Nu, .Tau, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Eta, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 96 ∧ verseTotal .Greek v0_362 = 15763 := ⟨rfl, rfl⟩

/-- Revelation 21:7 (Pym 60, 7073). -/
def v0_363 : VerseOf .Greek := [
    [.Omicron],
    [.Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 60 ∧ verseTotal .Greek v0_363 = 7073 := ⟨rfl, rfl⟩

/-- Revelation 21:8 (Pym 172, 16677). -/
def v0_364 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Epsilon, .Iota, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Mu, .Alpha, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Lambda, .Iota, .Mu, .Nu, .Eta],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Omega],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 172 ∧ verseTotal .Greek v0_364 = 16677 := ⟨rfl, rfl⟩

/-- Revelation 21:9 (Pym 148, 23032). -/
def v0_365 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Phi, .Iota, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Lambda, .Eta, .Gamma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 148 ∧ verseTotal .Greek v0_365 = 23032 := ⟨rfl, rfl⟩

/-- Revelation 21:10 (Pym 118, 9684). -/
def v0_366 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 118 ∧ verseTotal .Greek v0_366 = 9684 := ⟨rfl, rfl⟩

/-- Revelation 21:11 (Pym 80, 13572). -/
def v0_367 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Phi, .Omega, .Sigma, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Iota, .Mu, .Iota, .Omega, .Tau, .Alpha, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Iota, .Alpha, .Sigma, .Pi, .Iota, .Delta, .Iota],
    [.Kappa, .Rho, .Upsilon, .Sigma, .Tau, .Alpha, .Lambda, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 80 ∧ verseTotal .Greek v0_367 = 13572 := ⟨rfl, rfl⟩

/-- Revelation 21:12 (Pym 128, 18137). -/
def v0_368 : VerseOf .Greek := [
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 128 ∧ verseTotal .Greek v0_368 = 18137 := ⟨rfl, rfl⟩

/-- Revelation 21:13 (Pym 93, 12734). -/
def v0_369 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Omicron, .Rho, .Rho, .Alpha],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 93 ∧ verseTotal .Greek v0_369 = 12734 := ⟨rfl, rfl⟩

/-- Revelation 21:14 (Pym 89, 14356). -/
def v0_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 89 ∧ verseTotal .Greek v0_370 = 14356 := ⟨rfl, rfl⟩

/-- Revelation 21:15 (Pym 94, 12425). -/
def v0_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Rho, .Eta, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 94 ∧ verseTotal .Greek v0_371 = 12425 := ⟨rfl, rfl⟩

/-- Revelation 21:16 (Pym 145, 17892). -/
def v0_372 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Gamma, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Eta, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Tau, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Eta, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Psi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 145 ∧ verseTotal .Greek v0_372 = 17892 := ⟨rfl, rfl⟩

/-- Revelation 21:17 (Pym 83, 11322). -/
def v0_373 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Tau, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Pi, .Eta, .Chi, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 83 ∧ verseTotal .Greek v0_373 = 11322 := ⟨rfl, rfl⟩

/-- Revelation 21:18 (Pym 73, 9703). -/
def v0_374 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Delta, .Omega, .Mu, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Iota, .Alpha, .Sigma, .Pi, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Upsilon, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omega]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 73 ∧ verseTotal .Greek v0_374 = 9703 := ⟨rfl, rfl⟩

/-- Revelation 21:19 (Pym 127, 16698). -/
def v0_375 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Iota, .Mu, .Iota, .Omega],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Sigma, .Pi, .Iota, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Pi, .Phi, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Kappa, .Eta, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Mu, .Alpha, .Rho, .Alpha, .Gamma, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 127 ∧ verseTotal .Greek v0_375 = 16698 := ⟨rfl, rfl⟩

/-- Revelation 21:20 (Pym 133, 14466). -/
def v0_376 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Delta, .Omicron, .Nu, .Upsilon, .Xi],
    [.Omicron],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Gamma, .Delta, .Omicron, .Omicron, .SigmaFinal],
    [.Beta, .Eta, .Rho, .Upsilon, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Alpha, .Zeta, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Pi, .Rho, .Alpha, .Sigma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Alpha, .Kappa, .Iota, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 133 ∧ verseTotal .Greek v0_376 = 14466 := ⟨rfl, rfl⟩

/-- Revelation 21:21 (Pym 123, 15973). -/
def v0_377 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Upsilon, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 123 ∧ verseTotal .Greek v0_377 = 15973 := ⟨rfl, rfl⟩

/-- Revelation 21:22 (Pym 73, 7292). -/
def v0_378 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omega, .Rho],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 73 ∧ verseTotal .Greek v0_378 = 7292 := ⟨rfl, rfl⟩

/-- Revelation 21:23 (Pym 109, 14593). -/
def v0_379 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Omega, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 109 ∧ verseTotal .Greek v0_379 = 14593 := ⟨rfl, rfl⟩

/-- Revelation 21:24 (Pym 87, 11173). -/
def v0_380 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 87 ∧ verseTotal .Greek v0_380 = 11173 := ⟨rfl, rfl⟩

/-- Revelation 21:25 (Pym 55, 6451). -/
def v0_381 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Nu, .Upsilon, .Xi],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 55 ∧ verseTotal .Greek v0_381 = 6451 := ⟨rfl, rfl⟩

/-- Revelation 21:26 (Pym 46, 5419). -/
def v0_382 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 46 ∧ verseTotal .Greek v0_382 = 5419 := ⟨rfl, rfl⟩

/-- Revelation 21:27 (Pym 99, 10530). -/
def v0_383 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 99 ∧ verseTotal .Greek v0_383 = 10530 := ⟨rfl, rfl⟩

/-- Revelation 22:1 (Pym 92, 10608). -/
def v0_384 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Rho, .Upsilon, .Sigma, .Tau, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 92 ∧ verseTotal .Greek v0_384 = 10608 := ⟨rfl, rfl⟩

/-- Revelation 22:2 (Pym 157, 19106). -/
def v0_385 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Eta, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 157 ∧ verseTotal .Greek v0_385 = 19106 := ⟨rfl, rfl⟩

/-- Revelation 22:3 (Pym 97, 11559). -/
def v0_386 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 97 ∧ verseTotal .Greek v0_386 = 11559 := ⟨rfl, rfl⟩

/-- Revelation 22:4 (Pym 58, 10897). -/
def v0_387 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 58 ∧ verseTotal .Greek v0_387 = 10897 := ⟨rfl, rfl⟩

/-- Revelation 22:5 (Pym 125, 21485). -/
def v0_388 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Xi],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 125 ∧ verseTotal .Greek v0_388 = 21485 := ⟨rfl, rfl⟩

/-- Revelation 22:6 (Pym 144, 15830). -/
def v0_389 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 144 ∧ verseTotal .Greek v0_389 = 15830 := ⟨rfl, rfl⟩

/-- Revelation 22:7 (Pym 71, 10771). -/
def v0_390 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 71 ∧ verseTotal .Greek v0_390 = 10771 := ⟨rfl, rfl⟩

/-- Revelation 22:8 (Pym 118, 15729). -/
def v0_391 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 118 ∧ verseTotal .Greek v0_391 = 15729 := ⟨rfl, rfl⟩

/-- Revelation 22:9 (Pym 116, 19879). -/
def v0_392 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Rho, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Nu]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 116 ∧ verseTotal .Greek v0_392 = 19879 := ⟨rfl, rfl⟩

/-- Revelation 22:10 (Pym 81, 9584). -/
def v0_393 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 81 ∧ verseTotal .Greek v0_393 = 9584 := ⟨rfl, rfl⟩

/-- Revelation 22:11 (Pym 98, 11239). -/
def v0_394 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Tau, .Omega],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Rho, .Upsilon, .Pi, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Rho, .Upsilon, .Pi, .Alpha, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Omega],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Omega],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Omega],
    [.Epsilon, .Tau, .Iota]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 98 ∧ verseTotal .Greek v0_394 = 11239 := ⟨rfl, rfl⟩

/-- Revelation 22:12 (Pym 69, 9957). -/
def v0_395 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 69 ∧ verseTotal .Greek v0_395 = 9957 := ⟨rfl, rfl⟩

/-- Revelation 22:13 (Pym 48, 7731). -/
def v0_396 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron],
    [.Alpha, .Lambda, .Phi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omega],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 48 ∧ verseTotal .Greek v0_396 = 7731 := ⟨rfl, rfl⟩

/-- Revelation 22:14 (Pym 106, 14163). -/
def v0_397 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 106 ∧ verseTotal .Greek v0_397 = 14163 := ⟨rfl, rfl⟩

/-- Revelation 22:15 (Pym 87, 9504). -/
def v0_398 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Omega],
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Mu, .Alpha, .Kappa, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 87 ∧ verseTotal .Greek v0_398 = 9504 := ⟨rfl, rfl⟩

/-- Revelation 22:16 (Pym 113, 12188). -/
def v0_399 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Rho, .Iota, .Zeta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho],
    [.Omicron],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 113 ∧ verseTotal .Greek v0_399 = 12188 := ⟨rfl, rfl⟩
