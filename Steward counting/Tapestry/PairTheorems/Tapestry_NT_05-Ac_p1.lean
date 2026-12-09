/-!
# The Tapestry — NT 05-Ac, part 1 of 3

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


/-- Acts 1:1 (Pym 80, 8727). -/
def v0_0 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega],
    [.Theta, .Epsilon, .Omicron, .Phi, .Iota, .Lambda, .Epsilon],
    [.Omega, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 80 ∧ verseTotal .Greek v0_0 = 8727 := ⟨rfl, rfl⟩

/-- Acts 1:2 (Pym 76, 7152). -/
def v0_1 : VerseOf .Greek := [
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 76 ∧ verseTotal .Greek v0_1 = 7152 := ⟨rfl, rfl⟩

/-- Acts 1:3 (Pym 133, 14066). -/
def v0_2 : VerseOf .Greek := [
    [.Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Mu, .Eta, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Pi, .Tau, .Alpha, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 133 ∧ verseTotal .Greek v0_2 = 14066 := ⟨rfl, rfl⟩

/-- Acts 1:4 (Pym 108, 10212). -/
def v0_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 108 ∧ verseTotal .Greek v0_3 = 10212 := ⟨rfl, rfl⟩

/-- Acts 1:5 (Pym 85, 9193). -/
def v0_4 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 85 ∧ verseTotal .Greek v0_4 = 9193 := ⟨rfl, rfl⟩

/-- Acts 1:6 (Pym 93, 13824). -/
def v0_5 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Omicron, .Nu, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 93 ∧ verseTotal .Greek v0_5 = 13824 := ⟨rfl, rfl⟩

/-- Acts 1:7 (Pym 79, 10870). -/
def v0_6 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 79 ∧ verseTotal .Greek v0_6 = 10870 := ⟨rfl, rfl⟩

/-- Acts 1:8 (Pym 134, 14213). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 134 ∧ verseTotal .Greek v0_7 = 14213 := ⟨rfl, rfl⟩

/-- Acts 1:9 (Pym 74, 11501). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 74 ∧ verseTotal .Greek v0_8 = 11501 := ⟨rfl, rfl⟩

/-- Acts 1:10 (Pym 102, 10803). -/
def v0_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 102 ∧ verseTotal .Greek v0_9 = 10803 := ⟨rfl, rfl⟩

/-- Acts 1:11 (Pym 160, 17226). -/
def v0_10 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Lambda, .Eta, .Mu, .Phi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 160 ∧ verseTotal .Greek v0_10 = 17226 := ⟨rfl, rfl⟩

/-- Acts 1:12 (Pym 93, 11613). -/
def v0_11 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Alpha, .Pi, .Omicron],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 93 ∧ verseTotal .Greek v0_11 = 11613 := ⟨rfl, rfl⟩

/-- Acts 1:13 (Pym 176, 18495). -/
def v0_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omega, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Theta, .Omicron, .Lambda, .Omicron, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Phi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 176 ∧ verseTotal .Greek v0_12 = 18495 := ⟨rfl, rfl⟩

/-- Acts 1:14 (Pym 109, 13204). -/
def v0_13 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Sigma, .Upsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 109 ∧ verseTotal .Greek v0_13 = 13204 := ⟨rfl, rfl⟩

/-- Acts 1:15 (Pym 97, 13182). -/
def v0_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 97 ∧ verseTotal .Greek v0_14 = 13182 := ⟨rfl, rfl⟩

/-- Acts 1:16 (Pym 124, 12002). -/
def v0_15 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .Nu],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Pi, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Delta, .Eta, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 124 ∧ verseTotal .Greek v0_15 = 12002 := ⟨rfl, rfl⟩

/-- Acts 1:17 (Pym 61, 4965). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Iota, .Theta, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 61 ∧ verseTotal .Greek v0_16 = 4965 := ⟨rfl, rfl⟩

/-- Acts 1:18 (Pym 104, 11488). -/
def v0_17 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Upsilon, .Theta, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 104 ∧ verseTotal .Greek v0_17 = 11488 := ⟨rfl, rfl⟩

/-- Acts 1:19 (Pym 122, 16072). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Epsilon, .Lambda, .Delta, .Alpha, .Mu, .Alpha, .Chi],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 122 ∧ verseTotal .Greek v0_18 = 16072 := ⟨rfl, rfl⟩

/-- Acts 1:20 (Pym 108, 14028). -/
def v0_19 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Psi, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Lambda, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 108 ∧ verseTotal .Greek v0_19 = 14028 := ⟨rfl, rfl⟩

/-- Acts 1:21 (Pym 80, 10709). -/
def v0_20 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omega],
    [.Omega],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 80 ∧ verseTotal .Greek v0_20 = 10709 := ⟨rfl, rfl⟩

/-- Acts 1:22 (Pym 111, 15554). -/
def v0_21 : VerseOf .Greek := [
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta],
    [.Alpha, .Phi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 111 ∧ verseTotal .Greek v0_21 = 15554 := ⟨rfl, rfl⟩

/-- Acts 1:23 (Pym 67, 6138). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Sigma, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Iota, .Omicron, .Upsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Iota, .Alpha, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 67 ∧ verseTotal .Greek v0_22 = 6138 := ⟨rfl, rfl⟩

/-- Acts 1:24 (Pym 81, 10204). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Sigma, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omicron, .Gamma, .Nu, .Omega, .Sigma, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Nu, .Alpha]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 81 ∧ verseTotal .Greek v0_23 = 10204 := ⟨rfl, rfl⟩

/-- Acts 1:25 (Pym 89, 8253). -/
def v0_24 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Beta, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 89 ∧ verseTotal .Greek v0_24 = 8253 := ⟨rfl, rfl⟩

/-- Acts 1:26 (Pym 87, 9386). -/
def v0_25 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Psi, .Eta, .Phi, .Iota, .Sigma, .Theta, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 87 ∧ verseTotal .Greek v0_25 = 9386 := ⟨rfl, rfl⟩

/-- Acts 2:1 (Pym 66, 7756). -/
def v0_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Mu, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 66 ∧ verseTotal .Greek v0_26 = 7756 := ⟨rfl, rfl⟩

/-- Acts 2:2 (Pym 94, 10490). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Phi, .Nu, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Eta, .Chi, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Omicron, .Eta, .SigmaFinal],
    [.Beta, .Iota, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 94 ∧ verseTotal .Greek v0_27 = 10490 := ⟨rfl, rfl⟩

/-- Acts 2:3 (Pym 74, 9131). -/
def v0_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Mu, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 74 ∧ verseTotal .Greek v0_28 = 9131 := ⟨rfl, rfl⟩

/-- Acts 2:4 (Pym 102, 10045). -/
def v0_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Phi, .Theta, .Epsilon, .Gamma, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 102 ∧ verseTotal .Greek v0_29 = 10045 := ⟨rfl, rfl⟩

/-- Acts 2:5 (Pym 83, 8668). -/
def v0_30 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 83 ∧ verseTotal .Greek v0_30 = 8668 := ⟨rfl, rfl⟩

/-- Acts 2:6 (Pym 98, 13681). -/
def v0_31 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Upsilon, .Theta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 98 ∧ verseTotal .Greek v0_31 = 13681 := ⟨rfl, rfl⟩

/-- Acts 2:7 (Pym 74, 6928). -/
def v0_32 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 74 ∧ verseTotal .Greek v0_32 = 6928 := ⟨rfl, rfl⟩

/-- Acts 2:8 (Pym 58, 5523). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 58 ∧ verseTotal .Greek v0_33 = 5523 := ⟨rfl, rfl⟩

/-- Acts 2:9 (Pym 98, 6133). -/
def v0_34 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Theta, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Mu, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Pi, .Omicron, .Tau, .Alpha, .Mu, .Iota, .Alpha, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Pi, .Pi, .Alpha, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Nu, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 98 ∧ verseTotal .Greek v0_34 = 6133 := ⟨rfl, rfl⟩

/-- Acts 2:10 (Pym 85, 8849). -/
def v0_35 : VerseOf .Greek := [
    [.Phi, .Rho, .Upsilon, .Gamma, .Iota, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Mu, .Phi, .Upsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Iota, .Beta, .Upsilon, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 85 ∧ verseTotal .Greek v0_35 = 8849 := ⟨rfl, rfl⟩

/-- Acts 2:11 (Pym 98, 11364). -/
def v0_36 : VerseOf .Greek := [
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Rho, .Eta, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .Beta, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 98 ∧ verseTotal .Greek v0_36 = 11364 := ⟨rfl, rfl⟩

/-- Acts 2:12 (Pym 68, 5674). -/
def v0_37 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 68 ∧ verseTotal .Greek v0_37 = 5674 := ⟨rfl, rfl⟩

/-- Acts 2:13 (Pym 56, 5693). -/
def v0_38 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Chi, .Lambda, .Epsilon, .Upsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Epsilon, .Sigma, .Tau, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 56 ∧ verseTotal .Greek v0_38 = 5693 := ⟨rfl, rfl⟩

/-- Acts 2:14 (Pym 159, 19387). -/
def v0_39 : VerseOf .Greek := [
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Epsilon, .Pi, .Eta, .Rho, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Phi, .Theta, .Epsilon, .Gamma, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Tau, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 159 ∧ verseTotal .Greek v0_39 = 19387 := ⟨rfl, rfl⟩

/-- Acts 2:15 (Pym 63, 8397). -/
def v0_40 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 63 ∧ verseTotal .Greek v0_40 = 8397 := ⟨rfl, rfl⟩

/-- Acts 2:16 (Pym 43, 5636). -/
def v0_41 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Eta, .Lambda]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 43 ∧ verseTotal .Greek v0_41 = 5636 := ⟨rfl, rfl⟩

/-- Acts 2:17 (Pym 197, 23192). -/
def v0_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Chi, .Epsilon, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu, .Upsilon, .Pi, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Upsilon, .Pi, .Nu, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 197 ∧ verseTotal .Greek v0_42 = 23192 := ⟨rfl, rfl⟩

/-- Acts 2:18 (Pym 101, 12292). -/
def v0_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Chi, .Epsilon, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 101 ∧ verseTotal .Greek v0_43 = 12292 := ⟨rfl, rfl⟩

/-- Acts 2:19 (Pym 73, 9870). -/
def v0_44 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Tau, .Mu, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Pi, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 73 ∧ verseTotal .Greek v0_44 = 9870 := ⟨rfl, rfl⟩

/-- Acts 2:20 (Pym 90, 6782). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Eta]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 90 ∧ verseTotal .Greek v0_45 = 6782 := ⟨rfl, rfl⟩

/-- Acts 2:21 (Pym 50, 4958). -/
def v0_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 50 ∧ verseTotal .Greek v0_46 = 4958 := ⟨rfl, rfl⟩

/-- Acts 2:22 (Pym 172, 19340). -/
def v0_47 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 172 ∧ verseTotal .Greek v0_47 = 19340 := ⟨rfl, rfl⟩

/-- Acts 2:23 (Pym 82, 9910). -/
def v0_48 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Omega, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Eta],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Delta, .Omicron, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Pi, .Eta, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 82 ∧ verseTotal .Greek v0_48 = 9910 := ⟨rfl, rfl⟩

/-- Acts 2:24 (Pym 80, 10252). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omega, .Delta, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 80 ∧ verseTotal .Greek v0_49 = 10252 := ⟨rfl, rfl⟩

/-- Acts 2:25 (Pym 89, 10254). -/
def v0_50 : VerseOf .Greek := [
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Omicron, .Rho, .Omega, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Omega]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 89 ∧ verseTotal .Greek v0_50 = 10254 := ⟨rfl, rfl⟩

/-- Acts 2:26 (Pym 86, 8395). -/
def v0_51 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta, .Upsilon, .Phi, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 86 ∧ verseTotal .Greek v0_51 = 8395 := ⟨rfl, rfl⟩

/-- Acts 2:27 (Pym 72, 9076). -/
def v0_52 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 72 ∧ verseTotal .Greek v0_52 = 9076 := ⟨rfl, rfl⟩

/-- Acts 2:28 (Pym 60, 10245). -/
def v0_53 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 60 ∧ verseTotal .Greek v0_53 = 10245 := ⟨rfl, rfl⟩

/-- Acts 2:29 (Pym 136, 14293). -/
def v0_54 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Xi, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Alpha, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 136 ∧ verseTotal .Greek v0_54 = 14293 := ⟨rfl, rfl⟩

/-- Acts 2:30 (Pym 94, 15358). -/
def v0_55 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Rho, .Kappa, .Omega],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 94 ∧ verseTotal .Greek v0_55 = 15358 := ⟨rfl, rfl⟩

/-- Acts 2:31 (Pym 96, 11817). -/
def v0_56 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Phi, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 96 ∧ verseTotal .Greek v0_56 = 11817 := ⟨rfl, rfl⟩

/-- Acts 2:32 (Pym 55, 6336). -/
def v0_57 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 55 ∧ verseTotal .Greek v0_57 = 6336 := ⟨rfl, rfl⟩

/-- Acts 2:33 (Pym 112, 14747). -/
def v0_58 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Omega, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 112 ∧ verseTotal .Greek v0_58 = 14747 := ⟨rfl, rfl⟩

/-- Acts 2:34 (Pym 80, 10492). -/
def v0_59 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 80 ∧ verseTotal .Greek v0_59 = 10492 := ⟨rfl, rfl⟩

/-- Acts 2:35 (Pym 41, 8547). -/
def v0_60 : VerseOf .Greek := [
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 41 ∧ verseTotal .Greek v0_60 = 8547 := ⟨rfl, rfl⟩

/-- Acts 2:36 (Pym 106, 14900). -/
def v0_61 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Omega],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 106 ∧ verseTotal .Greek v0_61 = 14900 := ⟨rfl, rfl⟩

/-- Acts 2:37 (Pym 101, 10668). -/
def v0_62 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Upsilon, .Gamma, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 101 ∧ verseTotal .Greek v0_62 = 10668 := ⟨rfl, rfl⟩

/-- Acts 2:38 (Pym 138, 20965). -/
def v0_63 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 138 ∧ verseTotal .Greek v0_63 = 20965 := ⟨rfl, rfl⟩

/-- Acts 2:39 (Pym 95, 9268). -/
def v0_64 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 95 ∧ verseTotal .Greek v0_64 = 9268 := ⟨rfl, rfl⟩

/-- Acts 2:40 (Pym 92, 10199). -/
def v0_65 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 92 ∧ verseTotal .Greek v0_65 = 10199 := ⟨rfl, rfl⟩

/-- Acts 2:41 (Pym 94, 9442). -/
def v0_66 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Rho, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Alpha, .Iota]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 94 ∧ verseTotal .Greek v0_66 = 9442 := ⟨rfl, rfl⟩

/-- Acts 2:42 (Pym 88, 11728). -/
def v0_67 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 88 ∧ verseTotal .Greek v0_67 = 11728 := ⟨rfl, rfl⟩

/-- Acts 2:43 (Pym 66, 8018). -/
def v0_68 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Tau, .Epsilon],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Epsilon, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 66 ∧ verseTotal .Greek v0_68 = 8018 := ⟨rfl, rfl⟩

/-- Acts 2:44 (Pym 53, 5190). -/
def v0_69 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Alpha]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 53 ∧ verseTotal .Greek v0_69 = 5190 := ⟨rfl, rfl⟩

/-- Acts 2:45 (Pym 80, 6788). -/
def v0_70 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Pi, .Rho, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 80 ∧ verseTotal .Greek v0_70 = 6788 := ⟨rfl, rfl⟩

/-- Acts 2:46 (Pym 116, 11845). -/
def v0_71 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Lambda, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 116 ∧ verseTotal .Greek v0_71 = 11845 := ⟨rfl, rfl⟩

/-- Acts 2:47 (Pym 97, 10853). -/
def v0_72 : VerseOf .Greek := [
    [.Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omega, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 97 ∧ verseTotal .Greek v0_72 = 10853 := ⟨rfl, rfl⟩

/-- Acts 3:1 (Pym 68, 7320). -/
def v0_73 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 68 ∧ verseTotal .Greek v0_73 = 7320 := ⟨rfl, rfl⟩

/-- Acts 3:2 (Pym 159, 19128). -/
def v0_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Chi, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Nu],
    [.Epsilon, .Tau, .Iota, .Theta, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 159 ∧ verseTotal .Greek v0_74 = 19128 := ⟨rfl, rfl⟩

/-- Acts 3:3 (Pym 71, 6749). -/
def v0_75 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 71 ∧ verseTotal .Greek v0_75 = 6749 := ⟨rfl, rfl⟩

/-- Acts 3:4 (Pym 53, 6707). -/
def v0_76 : VerseOf .Greek := [
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Psi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 53 ∧ verseTotal .Greek v0_76 = 6707 := ⟨rfl, rfl⟩

/-- Acts 3:5 (Pym 41, 5349). -/
def v0_77 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 41 ∧ verseTotal .Greek v0_77 = 5349 := ⟨rfl, rfl⟩

/-- Acts 3:6 (Pym 108, 16131). -/
def v0_78 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 108 ∧ verseTotal .Greek v0_78 = 16131 := ⟨rfl, rfl⟩

/-- Acts 3:7 (Pym 88, 9879). -/
def v0_79 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Phi, .Upsilon, .Delta, .Rho, .Alpha]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 88 ∧ verseTotal .Greek v0_79 = 9879 := ⟨rfl, rfl⟩

/-- Acts 3:8 (Pym 97, 7980). -/
def v0_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 97 ∧ verseTotal .Greek v0_80 = 7980 := ⟨rfl, rfl⟩

/-- Acts 3:9 (Pym 51, 4442). -/
def v0_81 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 51 ∧ verseTotal .Greek v0_81 = 4442 := ⟨rfl, rfl⟩

/-- Acts 3:10 (Pym 130, 15795). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha, .Iota, .Alpha],
    [.Pi, .Upsilon, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Theta, .Alpha, .Mu, .Beta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Mu, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 130 ∧ verseTotal .Greek v0_82 = 15795 := ⟨rfl, rfl⟩

/-- Acts 3:11 (Pym 105, 12357). -/
def v0_83 : VerseOf .Greek := [
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Tau, .Omicron, .Alpha],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Theta, .Alpha, .Mu, .Beta, .Omicron, .Iota]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 105 ∧ verseTotal .Greek v0_83 = 12357 := ⟨rfl, rfl⟩

/-- Acts 3:12 (Pym 136, 13544). -/
def v0_84 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 136 ∧ verseTotal .Greek v0_84 = 13544 := ⟨rfl, rfl⟩

/-- Acts 3:13 (Pym 148, 15652). -/
def v0_85 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 148 ∧ verseTotal .Greek v0_85 = 15652 := ⟨rfl, rfl⟩

/-- Acts 3:14 (Pym 69, 5028). -/
def v0_86 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Phi, .Omicron, .Nu, .Epsilon, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 69 ∧ verseTotal .Greek v0_86 = 5028 := ⟨rfl, rfl⟩

/-- Acts 3:15 (Pym 72, 7445). -/
def v0_87 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Eta, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 72 ∧ verseTotal .Greek v0_87 = 7445 := ⟨rfl, rfl⟩

/-- Acts 3:16 (Pym 142, 19479). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Lambda, .Omicron, .Kappa, .Lambda, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 142 ∧ verseTotal .Greek v0_88 = 19479 := ⟨rfl, rfl⟩

/-- Acts 3:17 (Pym 61, 6587). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Rho, .Alpha, .Xi, .Alpha, .Tau, .Epsilon],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 61 ∧ verseTotal .Greek v0_89 = 6587 := ⟨rfl, rfl⟩

/-- Acts 3:18 (Pym 85, 12708). -/
def v0_90 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha],
    [.Pi, .Rho, .Omicron, .Kappa, .Alpha, .Tau, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 85 ∧ verseTotal .Greek v0_90 = 12708 := ⟨rfl, rfl⟩

/-- Acts 3:19 (Pym 61, 7190). -/
def v0_91 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Alpha, .Lambda, .Epsilon, .Iota, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 61 ∧ verseTotal .Greek v0_91 = 7190 := ⟨rfl, rfl⟩

/-- Acts 3:20 (Pym 96, 13592). -/
def v0_92 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Psi, .Upsilon, .Xi, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 96 ∧ verseTotal .Greek v0_92 = 13592 := ⟨rfl, rfl⟩

/-- Acts 3:21 (Pym 108, 16140). -/
def v0_93 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 108 ∧ verseTotal .Greek v0_93 = 16140 := ⟨rfl, rfl⟩

/-- Acts 3:22 (Pym 112, 15248). -/
def v0_94 : VerseOf .Greek := [
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Alpha, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 112 ∧ verseTotal .Greek v0_94 = 15248 := ⟨rfl, rfl⟩

/-- Acts 3:23 (Pym 72, 9202). -/
def v0_95 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omicron, .Lambda, .Epsilon, .Theta, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 72 ∧ verseTotal .Greek v0_95 = 9202 := ⟨rfl, rfl⟩

/-- Acts 3:24 (Pym 85, 7403). -/
def v0_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Alpha, .Mu, .Omicron, .Upsilon, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 85 ∧ verseTotal .Greek v0_96 = 7403 := ⟨rfl, rfl⟩

/-- Acts 3:25 (Pym 142, 16772). -/
def v0_97 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 142 ∧ verseTotal .Greek v0_97 = 16772 := ⟨rfl, rfl⟩

/-- Acts 3:26 (Pym 106, 15260). -/
def v0_98 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 106 ∧ verseTotal .Greek v0_98 = 15260 := ⟨rfl, rfl⟩

/-- Acts 4:1 (Pym 87, 10091). -/
def v0_99 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 87 ∧ verseTotal .Greek v0_99 = 10091 := ⟨rfl, rfl⟩

/-- Acts 4:2 (Pym 87, 8402). -/
def v0_100 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Pi, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 87 ∧ verseTotal .Greek v0_100 = 8402 := ⟨rfl, rfl⟩

/-- Acts 4:3 (Pym 71, 5810). -/
def v0_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Rho, .Alpha],
    [.Eta, .Delta, .Eta]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 71 ∧ verseTotal .Greek v0_101 = 5810 := ⟨rfl, rfl⟩

/-- Acts 4:4 (Pym 81, 10309). -/
def v0_102 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 81 ∧ verseTotal .Greek v0_102 = 10309 := ⟨rfl, rfl⟩

/-- Acts 4:5 (Pym 96, 12186). -/
def v0_103 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 96 ∧ verseTotal .Greek v0_103 = 12186 := ⟨rfl, rfl⟩

/-- Acts 4:6 (Pym 82, 7300). -/
def v0_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Nu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Upsilon]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 82 ∧ verseTotal .Greek v0_104 = 7300 := ⟨rfl, rfl⟩

/-- Acts 4:7 (Pym 83, 10715). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 83 ∧ verseTotal .Greek v0_105 = 10715 := ⟨rfl, rfl⟩

/-- Acts 4:8 (Pym 76, 9473). -/
def v0_106 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 76 ∧ verseTotal .Greek v0_106 = 9473 := ⟨rfl, rfl⟩

/-- Acts 4:9 (Pym 73, 7558). -/
def v0_107 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Upsilon, .Epsilon, .Rho, .Gamma, .Epsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 73 ∧ verseTotal .Greek v0_107 = 7558 := ⟨rfl, rfl⟩

/-- Acts 4:10 (Pym 155, 24526). -/
def v0_108 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Gamma, .Iota, .Eta, .SigmaFinal]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 155 ∧ verseTotal .Greek v0_108 = 24526 := ⟨rfl, rfl⟩

/-- Acts 4:11 (Pym 73, 9825). -/
def v0_109 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 73 ∧ verseTotal .Greek v0_109 = 9825 := ⟨rfl, rfl⟩

/-- Acts 4:12 (Pym 106, 11832). -/
def v0_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Eta],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta, .Epsilon, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 106 ∧ verseTotal .Greek v0_110 = 11832 := ⟨rfl, rfl⟩

/-- Acts 4:13 (Pym 140, 16760). -/
def v0_111 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Alpha, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 140 ∧ verseTotal .Greek v0_111 = 16760 := ⟨rfl, rfl⟩

/-- Acts 4:14 (Pym 73, 9179). -/
def v0_112 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 73 ∧ verseTotal .Greek v0_112 = 9179 := ⟨rfl, rfl⟩

/-- Acts 4:15 (Pym 64, 7717). -/
def v0_113 : VerseOf .Greek := [
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 64 ∧ verseTotal .Greek v0_113 = 7717 := ⟨rfl, rfl⟩

/-- Acts 4:16 (Pym 135, 14781). -/
def v0_114 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Rho, .Nu, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 135 ∧ verseTotal .Greek v0_114 = 14781 := ⟨rfl, rfl⟩

/-- Acts 4:17 (Pym 97, 9723). -/
def v0_115 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Epsilon, .Mu, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Lambda, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 97 ∧ verseTotal .Greek v0_115 = 9723 := ⟨rfl, rfl⟩

/-- Acts 4:18 (Pym 84, 7823). -/
def v0_116 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Theta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Theta, .Epsilon, .Gamma, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 84 ∧ verseTotal .Greek v0_116 = 7823 := ⟨rfl, rfl⟩

/-- Acts 4:19 (Pym 106, 11749). -/
def v0_117 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 106 ∧ verseTotal .Greek v0_117 = 11749 := ⟨rfl, rfl⟩

/-- Acts 4:20 (Pym 46, 2462). -/
def v0_118 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 46 ∧ verseTotal .Greek v0_118 = 2462 := ⟨rfl, rfl⟩

/-- Acts 4:21 (Pym 119, 13086). -/
def v0_119 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Pi, .Epsilon, .Iota, .Lambda, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .Tau, .Iota]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 119 ∧ verseTotal .Greek v0_119 = 13086 := ⟨rfl, rfl⟩

/-- Acts 4:22 (Pym 72, 9432). -/
def v0_120 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 72 ∧ verseTotal .Greek v0_120 = 9432 := ⟨rfl, rfl⟩

/-- Acts 4:23 (Pym 90, 8394). -/
def v0_121 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 90 ∧ verseTotal .Greek v0_121 = 8394 := ⟨rfl, rfl⟩

/-- Acts 4:24 (Pym 120, 11029). -/
def v0_122 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha],
    [.Sigma, .Upsilon],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 120 ∧ verseTotal .Greek v0_122 = 11029 := ⟨rfl, rfl⟩

/-- Acts 4:25 (Pym 96, 10136). -/
def v0_123 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Pi, .Alpha, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Phi, .Rho, .Upsilon, .Alpha, .Xi, .Alpha, .Nu],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 96 ∧ verseTotal .Greek v0_123 = 10136 := ⟨rfl, rfl⟩

/-- Acts 4:26 (Pym 93, 12467). -/
def v0_124 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 93 ∧ verseTotal .Greek v0_124 = 12467 := ⟨rfl, rfl⟩

/-- Acts 4:27 (Pym 120, 11532). -/
def v0_125 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Chi, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 120 ∧ verseTotal .Greek v0_125 = 11532 := ⟨rfl, rfl⟩

/-- Acts 4:28 (Pym 44, 4290). -/
def v0_126 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Pi, .Rho, .Omicron, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 44 ∧ verseTotal .Greek v0_126 = 4290 := ⟨rfl, rfl⟩

/-- Acts 4:29 (Pym 91, 9258). -/
def v0_127 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 91 ∧ verseTotal .Greek v0_127 = 9258 := ⟨rfl, rfl⟩

/-- Acts 4:30 (Pym 96, 9929). -/
def v0_128 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 96 ∧ verseTotal .Greek v0_128 = 9929 := ⟨rfl, rfl⟩

/-- Acts 4:31 (Pym 123, 13430). -/
def v0_129 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 123 ∧ verseTotal .Greek v0_129 = 13430 := ⟨rfl, rfl⟩

/-- Acts 4:32 (Pym 111, 15244). -/
def v0_130 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Alpha]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 111 ∧ verseTotal .Greek v0_130 = 15244 := ⟨rfl, rfl⟩

/-- Acts 4:33 (Pym 104, 11787). -/
def v0_131 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Alpha, .Pi, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 104 ∧ verseTotal .Greek v0_131 = 11787 := ⟨rfl, rfl⟩

/-- Acts 4:34 (Pym 100, 14925). -/
def v0_132 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Eta, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Tau, .Eta, .Tau, .Omicron, .Rho, .Epsilon, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Omega, .Nu],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Pi, .Rho, .Alpha, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 100 ∧ verseTotal .Greek v0_132 = 14925 := ⟨rfl, rfl⟩

/-- Acts 4:35 (Pym 74, 9287). -/
def v0_133 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota, .Theta, .Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Delta, .Iota, .Epsilon, .Delta, .Iota, .Delta, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 74 ∧ verseTotal .Greek v0_133 = 9287 := ⟨rfl, rfl⟩

/-- Acts 4:36 (Pym 99, 11946). -/
def v0_134 : VerseOf .Greek := [
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Upsilon, .Pi, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 99 ∧ verseTotal .Greek v0_134 = 11946 := ⟨rfl, rfl⟩

/-- Acts 4:37 (Pym 74, 10911). -/
def v0_135 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 74 ∧ verseTotal .Greek v0_135 = 10911 := ⟨rfl, rfl⟩

/-- Acts 5:1 (Pym 60, 6601). -/
def v0_136 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Sigma, .Alpha, .Pi, .Phi, .Iota, .Rho, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omega, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Tau, .Eta, .Mu, .Alpha]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 60 ∧ verseTotal .Greek v0_136 = 6601 := ⟨rfl, rfl⟩

/-- Acts 5:2 (Pym 96, 10629). -/
def v0_137 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omicron, .Sigma, .Phi, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Upsilon, .Iota, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 96 ∧ verseTotal .Greek v0_137 = 10629 := ⟨rfl, rfl⟩

/-- Acts 5:3 (Pym 115, 13167). -/
def v0_138 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Sigma, .Phi, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 115 ∧ verseTotal .Greek v0_138 = 13167 := ⟨rfl, rfl⟩

/-- Acts 5:4 (Pym 109, 14540). -/
def v0_139 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Alpha, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Psi, .Epsilon, .Upsilon, .Sigma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 109 ∧ verseTotal .Greek v0_139 = 14540 := ⟨rfl, rfl⟩

/-- Acts 5:5 (Pym 88, 12005). -/
def v0_140 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Psi, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 88 ∧ verseTotal .Greek v0_140 = 12005 := ⟨rfl, rfl⟩

/-- Acts 5:6 (Pym 59, 6110). -/
def v0_141 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Psi, .Alpha, .Nu]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 59 ∧ verseTotal .Greek v0_141 = 6110 := ⟨rfl, rfl⟩

/-- Acts 5:7 (Pym 66, 8258). -/
def v0_142 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Omega, .Rho, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Upsilon, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 66 ∧ verseTotal .Greek v0_142 = 8258 := ⟨rfl, rfl⟩

/-- Acts 5:8 (Pym 77, 8663). -/
def v0_143 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omicron, .Sigma, .Theta, .Epsilon],
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 77 ∧ verseTotal .Greek v0_143 = 8663 := ⟨rfl, rfl⟩

/-- Acts 5:9 (Pym 116, 15070). -/
def v0_144 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Theta, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Delta, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Theta, .Alpha, .Psi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Iota, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 116 ∧ verseTotal .Greek v0_144 = 15070 := ⟨rfl, rfl⟩

/-- Acts 5:10 (Pym 124, 11982). -/
def v0_145 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Psi, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Psi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 124 ∧ verseTotal .Greek v0_145 = 11982 := ⟨rfl, rfl⟩

/-- Acts 5:11 (Pym 68, 6767). -/
def v0_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 68 ∧ verseTotal .Greek v0_146 = 6767 := ⟨rfl, rfl⟩

/-- Acts 5:12 (Pym 102, 13577). -/
def v0_147 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Epsilon, .Gamma, .Iota, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Tau, .Omicron, .Alpha],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 102 ∧ verseTotal .Greek v0_147 = 13577 := ⟨rfl, rfl⟩

/-- Acts 5:13 (Pym 62, 7078). -/
def v0_148 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 62 ∧ verseTotal .Greek v0_148 = 7078 := ⟨rfl, rfl⟩

/-- Acts 5:14 (Pym 62, 8289). -/
def v0_149 : VerseOf .Greek := [
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Pi, .Lambda, .Eta, .Theta, .Eta],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 62 ∧ verseTotal .Greek v0_149 = 8289 := ⟨rfl, rfl⟩

/-- Acts 5:15 (Pym 119, 13132). -/
def v0_150 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Theta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Nu],
    [.Eta],
    [.Sigma, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Iota, .Alpha, .Sigma, .Eta],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 119 ∧ verseTotal .Greek v0_150 = 13132 := ⟨rfl, rfl⟩

/-- Acts 5:16 (Pym 123, 15455). -/
def v0_151 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Xi],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 123 ∧ verseTotal .Greek v0_151 = 15455 := ⟨rfl, rfl⟩

/-- Acts 5:17 (Pym 78, 10172). -/
def v0_152 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 78 ∧ verseTotal .Greek v0_152 = 10172 := ⟨rfl, rfl⟩

/-- Acts 5:18 (Pym 68, 7037). -/
def v0_153 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Delta, .Eta, .Mu, .Omicron, .Sigma, .Iota, .Alpha]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 68 ∧ verseTotal .Greek v0_153 = 7037 := ⟨rfl, rfl⟩

/-- Acts 5:19 (Pym 69, 8206). -/
def v0_154 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 69 ∧ verseTotal .Greek v0_154 = 8206 := ⟨rfl, rfl⟩

/-- Acts 5:20 (Pym 67, 10272). -/
def v0_155 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 67 ∧ verseTotal .Greek v0_155 = 10272 := ⟨rfl, rfl⟩

/-- Acts 5:21 (Pym 188, 20134). -/
def v0_156 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Rho, .Theta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 188 ∧ verseTotal .Greek v0_156 = 20134 := ⟨rfl, rfl⟩

/-- Acts 5:22 (Pym 74, 7979). -/
def v0_157 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 74 ∧ verseTotal .Greek v0_157 = 7979 := ⟨rfl, rfl⟩

/-- Acts 5:23 (Pym 117, 14791). -/
def v0_158 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 117 ∧ verseTotal .Greek v0_158 = 14791 := ⟨rfl, rfl⟩

/-- Acts 5:24 (Pym 96, 13842). -/
def v0_159 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 96 ∧ verseTotal .Greek v0_159 = 13842 := ⟨rfl, rfl⟩

/-- Acts 5:25 (Pym 109, 11520). -/
def v0_160 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 109 ∧ verseTotal .Greek v0_160 = 11520 := ⟨rfl, rfl⟩

/-- Acts 5:26 (Pym 90, 11215). -/
def v0_161 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Beta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Lambda, .Iota, .Theta, .Alpha, .Sigma, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 90 ∧ verseTotal .Greek v0_161 = 11215 := ⟨rfl, rfl⟩

/-- Acts 5:27 (Pym 65, 9950). -/
def v0_162 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 65 ∧ verseTotal .Greek v0_162 = 9950 := ⟨rfl, rfl⟩

/-- Acts 5:28 (Pym 154, 17613). -/
def v0_163 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 154 ∧ verseTotal .Greek v0_163 = 17613 := ⟨rfl, rfl⟩

/-- Acts 5:29 (Pym 69, 5609). -/
def v0_164 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Epsilon, .Iota, .Theta, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 69 ∧ verseTotal .Greek v0_164 = 5609 := ⟨rfl, rfl⟩

/-- Acts 5:30 (Pym 71, 8568). -/
def v0_165 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 71 ∧ verseTotal .Greek v0_165 = 8568 := ⟨rfl, rfl⟩

/-- Acts 5:31 (Pym 88, 12910). -/
def v0_166 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Alpha],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 88 ∧ verseTotal .Greek v0_166 = 12910 := ⟨rfl, rfl⟩

/-- Acts 5:32 (Pym 87, 12514). -/
def v0_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Theta, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 87 ∧ verseTotal .Greek v0_167 = 12514 := ⟨rfl, rfl⟩

/-- Acts 5:33 (Pym 49, 4585). -/
def v0_168 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Pi, .Rho, .Iota, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 49 ∧ verseTotal .Greek v0_168 = 4585 := ⟨rfl, rfl⟩

/-- Acts 5:34 (Pym 115, 15271). -/
def v0_169 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Gamma, .Alpha, .Mu, .Alpha, .Lambda, .Iota, .Eta, .Lambda],
    [.Nu, .Omicron, .Mu, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 115 ∧ verseTotal .Greek v0_169 = 15271 := ⟨rfl, rfl⟩

/-- Acts 5:35 (Pym 89, 10373). -/
def v0_170 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 89 ∧ verseTotal .Greek v0_170 = 10373 := ⟨rfl, rfl⟩

/-- Acts 5:36 (Pym 154, 18997). -/
def v0_171 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Theta, .Epsilon, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Lambda, .Iota, .Theta, .Eta],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho, .Epsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Epsilon, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 154 ∧ verseTotal .Greek v0_171 = 18997 := ⟨rfl, rfl⟩

/-- Acts 5:37 (Pym 138, 14669). -/
def v0_172 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Phi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 138 ∧ verseTotal .Greek v0_172 = 14669 := ⟨rfl, rfl⟩

/-- Acts 5:38 (Pym 111, 17115). -/
def v0_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Eta],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 111 ∧ verseTotal .Greek v0_173 = 17115 := ⟨rfl, rfl⟩

/-- Acts 5:39 (Pym 82, 9032). -/
def v0_174 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Mu, .Alpha, .Chi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 82 ∧ verseTotal .Greek v0_174 = 9032 := ⟨rfl, rfl⟩

/-- Acts 5:40 (Pym 91, 8436). -/
def v0_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 91 ∧ verseTotal .Greek v0_175 = 8436 := ⟨rfl, rfl⟩

/-- Acts 5:41 (Pym 91, 11774). -/
def v0_176 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Xi, .Iota, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 91 ∧ verseTotal .Greek v0_176 = 11774 := ⟨rfl, rfl⟩

/-- Acts 5:42 (Pym 88, 9041). -/
def v0_177 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 88 ∧ verseTotal .Greek v0_177 = 9041 := ⟨rfl, rfl⟩

/-- Acts 6:1 (Pym 140, 18363). -/
def v0_178 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Rho, .Iota, .Nu, .Eta],
    [.Alpha, .Iota],
    [.Chi, .Eta, .Rho, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 140 ∧ verseTotal .Greek v0_178 = 18363 := ⟨rfl, rfl⟩

/-- Acts 6:2 (Pym 113, 11546). -/
def v0_179 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 113 ∧ verseTotal .Greek v0_179 = 11546 := ⟨rfl, rfl⟩

/-- Acts 6:3 (Pym 108, 13321). -/
def v0_180 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 108 ∧ verseTotal .Greek v0_180 = 13321 := ⟨rfl, rfl⟩

/-- Acts 6:4 (Pym 54, 5240). -/
def v0_181 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 54 ∧ verseTotal .Greek v0_181 = 5240 := ⟨rfl, rfl⟩

/-- Acts 6:5 (Pym 176, 16438). -/
def v0_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Chi, .Omicron, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Alpha, .Nu, .Omicron, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Mu, .Epsilon, .Nu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Omicron, .Lambda, .Alpha, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Alpha]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 176 ∧ verseTotal .Greek v0_182 = 16438 := ⟨rfl, rfl⟩

/-- Acts 6:6 (Pym 68, 8948). -/
def v0_183 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 68 ∧ verseTotal .Greek v0_183 = 8948 := ⟨rfl, rfl⟩

/-- Acts 6:7 (Pym 109, 14128). -/
def v0_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 109 ∧ verseTotal .Greek v0_184 = 14128 := ⟨rfl, rfl⟩

/-- Acts 6:8 (Pym 68, 7821). -/
def v0_185 : VerseOf .Greek := [
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 68 ∧ verseTotal .Greek v0_185 = 7821 := ⟨rfl, rfl⟩

/-- Acts 6:9 (Pym 126, 16592). -/
def v0_186 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Iota, .Beta, .Epsilon, .Rho, .Tau, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omega]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 126 ∧ verseTotal .Greek v0_186 = 16592 := ⟨rfl, rfl⟩

/-- Acts 6:10 (Pym 49, 6768). -/
def v0_187 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Omega],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 49 ∧ verseTotal .Greek v0_187 = 6768 := ⟨rfl, rfl⟩

/-- Acts 6:11 (Pym 85, 8775). -/
def v0_188 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 85 ∧ verseTotal .Greek v0_188 = 8775 := ⟨rfl, rfl⟩

/-- Acts 6:12 (Pym 107, 11167). -/
def v0_189 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Iota, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Rho, .Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 107 ∧ verseTotal .Greek v0_189 = 11167 := ⟨rfl, rfl⟩

/-- Acts 6:13 (Pym 97, 13939). -/
def v0_190 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 97 ∧ verseTotal .Greek v0_190 = 13939 := ⟨rfl, rfl⟩

/-- Acts 6:14 (Pym 107, 12295). -/
def v0_191 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Eta],
    [.Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 107 ∧ verseTotal .Greek v0_191 = 12295 := ⟨rfl, rfl⟩

/-- Acts 6:15 (Pym 92, 12023). -/
def v0_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 92 ∧ verseTotal .Greek v0_192 = 12023 := ⟨rfl, rfl⟩

/-- Acts 7:1 (Pym 33, 5057). -/
def v0_193 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 33 ∧ verseTotal .Greek v0_193 = 5057 := ⟨rfl, rfl⟩

/-- Acts 7:2 (Pym 118, 12672). -/
def v0_194 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Omega, .Phi, .Theta, .Eta],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron, .Nu, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Pi, .Omicron, .Tau, .Alpha, .Mu, .Iota, .Alpha],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Rho, .Alpha, .Nu]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 118 ∧ verseTotal .Greek v0_194 = 12672 := ⟨rfl, rfl⟩

/-- Acts 7:3 (Pym 84, 7603). -/
def v0_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Epsilon, .Iota, .Xi, .Omega]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 84 ∧ verseTotal .Greek v0_195 = 7603 := ⟨rfl, rfl⟩

/-- Acts 7:4 (Pym 130, 14980). -/
def v0_196 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Omega, .Kappa, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 130 ∧ verseTotal .Greek v0_196 = 14980 := ⟨rfl, rfl⟩

/-- Acts 7:5 (Pym 132, 17746). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Beta, .Eta, .Mu, .Alpha],
    [.Pi, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Chi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 132 ∧ verseTotal .Greek v0_197 = 17746 := ⟨rfl, rfl⟩

/-- Acts 7:6 (Pym 105, 12492). -/
def v0_198 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Gamma, .Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 105 ∧ verseTotal .Greek v0_198 = 12492 := ⟨rfl, rfl⟩

/-- Acts 7:7 (Pym 99, 14429). -/
def v0_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 99 ∧ verseTotal .Greek v0_199 = 14429 := ⟨rfl, rfl⟩

/-- Acts 7:8 (Pym 131, 14122). -/
def v0_200 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Tau, .Epsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Omicron, .Gamma, .Delta, .Omicron, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Rho, .Chi, .Alpha, .SigmaFinal]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 131 ∧ verseTotal .Greek v0_200 = 14122 := ⟨rfl, rfl⟩

/-- Acts 7:9 (Pym 70, 8521). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .Rho, .Chi, .Alpha, .Iota],
    [.Zeta, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 70 ∧ verseTotal .Greek v0_201 = 8521 := ⟨rfl, rfl⟩

/-- Acts 7:10 (Pym 151, 20601). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Sigma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Phi, .Alpha, .Rho, .Alpha, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 151 ∧ verseTotal .Greek v0_202 = 20601 := ⟨rfl, rfl⟩

/-- Acts 7:11 (Pym 90, 9448). -/
def v0_203 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Nu, .Alpha, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 90 ∧ verseTotal .Greek v0_203 = 9448 := ⟨rfl, rfl⟩

/-- Acts 7:12 (Pym 67, 8511). -/
def v0_204 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Iota, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 67 ∧ verseTotal .Greek v0_204 = 8511 := ⟨rfl, rfl⟩

/-- Acts 7:13 (Pym 83, 14088). -/
def v0_205 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Phi, .Alpha, .Rho, .Alpha, .Omega],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Sigma, .Eta, .Phi]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 83 ∧ verseTotal .Greek v0_205 = 14088 := ⟨rfl, rfl⟩

/-- Acts 7:14 (Pym 93, 10736). -/
def v0_206 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 93 ∧ verseTotal .Greek v0_206 = 10736 := ⟨rfl, rfl⟩

/-- Acts 7:15 (Pym 60, 6339). -/
def v0_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 60 ∧ verseTotal .Greek v0_207 = 6339 := ⟨rfl, rfl⟩

/-- Acts 7:16 (Pym 94, 13520). -/
def v0_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Chi, .Epsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Omega],
    [.Omega, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Epsilon, .Mu, .Mu, .Omega, .Rho],
    [.Epsilon, .Nu],
    [.Sigma, .Upsilon, .Chi, .Epsilon, .Mu]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 94 ∧ verseTotal .Greek v0_208 = 13520 := ⟨rfl, rfl⟩

/-- Acts 7:17 (Pym 92, 9595). -/
def v0_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Eta, .Upsilon, .Xi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omega]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 92 ∧ verseTotal .Greek v0_209 = 9595 := ⟨rfl, rfl⟩

/-- Acts 7:18 (Pym 53, 6997). -/
def v0_210 : VerseOf .Greek := [
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 53 ∧ verseTotal .Greek v0_210 = 6997 := ⟨rfl, rfl⟩

/-- Acts 7:19 (Pym 96, 12732). -/
def v0_211 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Omicron, .Phi, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Rho, .Epsilon, .Phi, .Eta],
    [.Epsilon, .Kappa, .Theta, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Zeta, .Omega, .Omicron, .Gamma, .Omicron, .Nu, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 96 ∧ verseTotal .Greek v0_211 = 12732 := ⟨rfl, rfl⟩

/-- Acts 7:20 (Pym 76, 12086). -/
def v0_212 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Tau, .Rho, .Alpha, .Phi, .Eta],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 76 ∧ verseTotal .Greek v0_212 = 12086 := ⟨rfl, rfl⟩

/-- Acts 7:21 (Pym 73, 9215). -/
def v0_213 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Phi, .Alpha, .Rho, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Theta, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 73 ∧ verseTotal .Greek v0_213 = 9215 := ⟨rfl, rfl⟩

/-- Acts 7:22 (Pym 69, 8045). -/
def v0_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 69 ∧ verseTotal .Greek v0_214 = 8045 := ⟨rfl, rfl⟩

/-- Acts 7:23 (Pym 106, 15295). -/
def v0_215 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 106 ∧ verseTotal .Greek v0_215 = 15295 := ⟨rfl, rfl⟩

/-- Acts 7:24 (Pym 83, 8605). -/
def v0_216 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Mu, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Iota, .Omicron, .Nu]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 83 ∧ verseTotal .Greek v0_216 = 8605 := ⟨rfl, rfl⟩

/-- Acts 7:25 (Pym 86, 10873). -/
def v0_217 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 86 ∧ verseTotal .Greek v0_217 = 10873 := ⟨rfl, rfl⟩

/-- Acts 7:26 (Pym 109, 11876). -/
def v0_218 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 109 ∧ verseTotal .Greek v0_218 = 11876 := ⟨rfl, rfl⟩

/-- Acts 7:27 (Pym 75, 10003). -/
def v0_219 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omega, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Sigma, .Tau, .Eta, .Nu],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 75 ∧ verseTotal .Greek v0_219 = 10003 := ⟨rfl, rfl⟩

/-- Acts 7:28 (Pym 51, 4357). -/
def v0_220 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Sigma, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Iota, .Omicron, .Nu]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 51 ∧ verseTotal .Greek v0_220 = 4357 := ⟨rfl, rfl⟩

/-- Acts 7:29 (Pym 74, 10130). -/
def v0_221 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Eta],
    [.Mu, .Alpha, .Delta, .Iota, .Alpha, .Mu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 74 ∧ verseTotal .Greek v0_221 = 10130 := ⟨rfl, rfl⟩

/-- Acts 7:30 (Pym 83, 13278). -/
def v0_222 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Lambda, .Omicron, .Gamma, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 83 ∧ verseTotal .Greek v0_222 = 13278 := ⟨rfl, rfl⟩

/-- Acts 7:31 (Pym 76, 10311). -/
def v0_223 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Phi, .Omega, .Nu, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 76 ∧ verseTotal .Greek v0_223 = 10311 := ⟨rfl, rfl⟩

/-- Acts 7:32 (Pym 92, 10526). -/
def v0_224 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Epsilon, .Nu, .Tau, .Rho, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 92 ∧ verseTotal .Greek v0_224 = 10526 := ⟨rfl, rfl⟩

/-- Acts 7:33 (Pym 73, 10601). -/
def v0_225 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omega],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Gamma, .Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 73 ∧ verseTotal .Greek v0_225 = 10601 := ⟨rfl, rfl⟩

/-- Acts 7:34 (Pym 125, 16455). -/
def v0_226 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Gamma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 125 ∧ verseTotal .Greek v0_226 = 16455 := ⟨rfl, rfl⟩

/-- Acts 7:35 (Pym 147, 20521). -/
def v0_227 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Sigma, .Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Tau, .Omega]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 147 ∧ verseTotal .Greek v0_227 = 20521 := ⟨rfl, rfl⟩

/-- Acts 7:36 (Pym 97, 9839). -/
def v0_228 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Gamma, .Eta],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Upsilon, .Theta, .Rho, .Alpha],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 97 ∧ verseTotal .Greek v0_228 = 9839 := ⟨rfl, rfl⟩

/-- Acts 7:37 (Pym 85, 12958). -/
def v0_229 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 85 ∧ verseTotal .Greek v0_229 = 12958 := ⟨rfl, rfl⟩

/-- Acts 7:38 (Pym 129, 16837). -/
def v0_230 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Sigma, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 129 ∧ verseTotal .Greek v0_230 = 16837 := ⟨rfl, rfl⟩

/-- Acts 7:39 (Pym 95, 10763). -/
def v0_231 : VerseOf .Greek := [
    [.Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Eta, .Kappa, .Omicron, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Nu]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 95 ∧ verseTotal .Greek v0_231 = 10763 := ⟨rfl, rfl⟩

/-- Acts 7:40 (Pym 116, 14501). -/
def v0_232 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Alpha, .Rho, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 116 ∧ verseTotal .Greek v0_232 = 14501 := ⟨rfl, rfl⟩

/-- Acts 7:41 (Pym 102, 13178). -/
def v0_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Omicron, .Sigma, .Chi, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 102 ∧ verseTotal .Greek v0_233 = 13178 := ⟨rfl, rfl⟩

/-- Acts 7:42 (Pym 160, 19843). -/
def v0_234 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Phi, .Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 160 ∧ verseTotal .Greek v0_234 = 19843 := ⟨rfl, rfl⟩

/-- Acts 7:43 (Pym 123, 15135). -/
def v0_235 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Lambda, .Omicron, .Chi],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Rho, .Alpha, .Iota, .Phi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Omicron, .Iota, .Kappa, .Iota, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Beta, .Alpha, .Beta, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 123 ∧ verseTotal .Greek v0_235 = 15135 := ⟨rfl, rfl⟩

/-- Acts 7:44 (Pym 105, 15230). -/
def v0_236 : VerseOf .Greek := [
    [.Eta],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Iota]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 105 ∧ verseTotal .Greek v0_236 = 15230 := ⟨rfl, rfl⟩

/-- Acts 7:45 (Pym 125, 18407). -/
def v0_237 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Chi, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Xi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 125 ∧ verseTotal .Greek v0_237 = 18407 := ⟨rfl, rfl⟩

/-- Acts 7:46 (Pym 59, 9264). -/
def v0_238 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Omega, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 59 ∧ verseTotal .Greek v0_238 = 9264 := ⟨rfl, rfl⟩

/-- Acts 7:47 (Pym 29, 3537). -/
def v0_239 : VerseOf .Greek := [
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 29 ∧ verseTotal .Greek v0_239 = 3537 := ⟨rfl, rfl⟩

/-- Acts 7:48 (Pym 56, 7524). -/
def v0_240 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 56 ∧ verseTotal .Greek v0_240 = 7524 := ⟨rfl, rfl⟩

/-- Acts 7:49 (Pym 104, 11645). -/
def v0_241 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Eta],
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Alpha, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 104 ∧ verseTotal .Greek v0_241 = 11645 := ⟨rfl, rfl⟩

/-- Acts 7:50 (Pym 30, 4175). -/
def v0_242 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 30 ∧ verseTotal .Greek v0_242 = 4175 := ⟨rfl, rfl⟩

/-- Acts 7:51 (Pym 105, 13978). -/
def v0_243 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Rho, .Iota, .Tau, .Mu, .Eta, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Iota, .Pi, .Tau, .Epsilon, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 105 ∧ verseTotal .Greek v0_243 = 13978 := ⟨rfl, rfl⟩

/-- Acts 7:52 (Pym 132, 16639). -/
def v0_244 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 132 ∧ verseTotal .Greek v0_244 = 16639 := ⟨rfl, rfl⟩

/-- Acts 7:53 (Pym 55, 5143). -/
def v0_245 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 55 ∧ verseTotal .Greek v0_245 = 5143 := ⟨rfl, rfl⟩

/-- Acts 7:54 (Pym 71, 9063). -/
def v0_246 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Iota, .Epsilon, .Pi, .Rho, .Iota, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Rho, .Upsilon, .Chi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 71 ∧ verseTotal .Greek v0_246 = 9063 := ⟨rfl, rfl⟩

/-- Acts 7:55 (Pym 94, 11565). -/
def v0_247 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 94 ∧ verseTotal .Greek v0_247 = 11565 := ⟨rfl, rfl⟩

/-- Acts 7:56 (Pym 84, 12635). -/
def v0_248 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Nu, .Omicron, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 84 ∧ verseTotal .Greek v0_248 = 12635 := ⟨rfl, rfl⟩

/-- Acts 7:57 (Pym 66, 9609). -/
def v0_249 : VerseOf .Greek := [
    [.Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 66 ∧ verseTotal .Greek v0_249 = 9609 := ⟨rfl, rfl⟩

/-- Acts 7:58 (Pym 106, 12289). -/
def v0_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 106 ∧ verseTotal .Greek v0_250 = 12289 := ⟨rfl, rfl⟩

/-- Acts 7:59 (Pym 74, 6453). -/
def v0_251 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Xi, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 74 ∧ verseTotal .Greek v0_251 = 6453 := ⟨rfl, rfl⟩

/-- Acts 7:60 (Pym 88, 9331). -/
def v0_252 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Tau, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 88 ∧ verseTotal .Greek v0_252 = 9331 := ⟨rfl, rfl⟩

/-- Acts 8:1 (Pym 174, 18221). -/
def v0_253 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 174 ∧ verseTotal .Greek v0_253 = 18221 := ⟨rfl, rfl⟩

/-- Acts 8:2 (Pym 67, 6399). -/
def v0_254 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Omicron, .Pi, .Epsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 67 ∧ verseTotal .Greek v0_254 = 6399 := ⟨rfl, rfl⟩

/-- Acts 8:3 (Pym 101, 10715). -/
def v0_255 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Upsilon, .Mu, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 101 ∧ verseTotal .Greek v0_255 = 10715 := ⟨rfl, rfl⟩

/-- Acts 8:4 (Pym 50, 3184). -/
def v0_256 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 50 ∧ verseTotal .Greek v0_256 = 3184 := ⟨rfl, rfl⟩

/-- Acts 8:5 (Pym 66, 7802). -/
def v0_257 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 66 ∧ verseTotal .Greek v0_257 = 7802 := ⟨rfl, rfl⟩

/-- Acts 8:6 (Pym 98, 10412). -/
def v0_258 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 98 ∧ verseTotal .Greek v0_258 = 10412 := ⟨rfl, rfl⟩

/-- Acts 8:7 (Pym 102, 12195). -/
def v0_259 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Alpha],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Xi, .Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 102 ∧ verseTotal .Greek v0_259 = 12195 := ⟨rfl, rfl⟩

/-- Acts 8:8 (Pym 33, 2023). -/
def v0_260 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 33 ∧ verseTotal .Greek v0_260 = 2023 := ⟨rfl, rfl⟩

/-- Acts 8:9 (Pym 103, 11196). -/
def v0_261 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Mu, .Alpha, .Gamma, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 103 ∧ verseTotal .Greek v0_261 = 11196 := ⟨rfl, rfl⟩

/-- Acts 8:10 (Pym 84, 9920). -/
def v0_262 : VerseOf .Greek := [
    [.Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 84 ∧ verseTotal .Greek v0_262 = 9920 := ⟨rfl, rfl⟩

/-- Acts 8:11 (Pym 59, 8390). -/
def v0_263 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega],
    [.Chi, .Rho, .Omicron, .Nu, .Omega],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Gamma, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Alpha, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 59 ∧ verseTotal .Greek v0_263 = 8390 := ⟨rfl, rfl⟩

/-- Acts 8:12 (Pym 117, 14340). -/
def v0_264 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 117 ∧ verseTotal .Greek v0_264 = 14340 := ⟨rfl, rfl⟩

/-- Acts 8:13 (Pym 111, 13507). -/
def v0_265 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Omicron]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 111 ∧ verseTotal .Greek v0_265 = 13507 := ⟨rfl, rfl⟩

/-- Acts 8:14 (Pym 108, 10527). -/
def v0_266 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Kappa, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 108 ∧ verseTotal .Greek v0_266 = 10527 := ⟨rfl, rfl⟩

/-- Acts 8:15 (Pym 59, 7563). -/
def v0_267 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 59 ∧ verseTotal .Greek v0_267 = 7563 := ⟨rfl, rfl⟩

/-- Acts 8:16 (Pym 86, 10992). -/
def v0_268 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Nu],
    [.Epsilon, .Pi],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Beta, .Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 86 ∧ verseTotal .Greek v0_268 = 10992 := ⟨rfl, rfl⟩

/-- Acts 8:17 (Pym 54, 5203). -/
def v0_269 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 54 ∧ verseTotal .Greek v0_269 = 5203 := ⟨rfl, rfl⟩

/-- Acts 8:18 (Pym 90, 13693). -/
def v0_270 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 90 ∧ verseTotal .Greek v0_270 = 13693 := ⟨rfl, rfl⟩

/-- Acts 8:19 (Pym 70, 7701). -/
def v0_271 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Mu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Omega],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 70 ∧ verseTotal .Greek v0_271 = 7701 := ⟨rfl, rfl⟩

/-- Acts 8:20 (Pym 100, 12087). -/
def v0_272 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 100 ∧ verseTotal .Greek v0_272 = 12087 := ⟨rfl, rfl⟩

/-- Acts 8:21 (Pym 79, 10598). -/
def v0_273 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 79 ∧ verseTotal .Greek v0_273 = 10598 := ⟨rfl, rfl⟩

/-- Acts 8:22 (Pym 92, 9433). -/
def v0_274 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Eta, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Theta, .Eta, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Nu, .Omicron, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 92 ∧ verseTotal .Greek v0_274 = 9433 := ⟨rfl, rfl⟩

/-- Acts 8:23 (Pym 46, 4390). -/
def v0_275 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Iota, .Kappa, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Rho, .Omega],
    [.Sigma, .Epsilon],
    [.Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 46 ∧ verseTotal .Greek v0_275 = 4390 := ⟨rfl, rfl⟩

/-- Acts 8:24 (Pym 86, 8276). -/
def v0_276 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 86 ∧ verseTotal .Greek v0_276 = 8276 := ⟨rfl, rfl⟩

/-- Acts 8:25 (Pym 114, 13337). -/
def v0_277 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 114 ∧ verseTotal .Greek v0_277 = 13337 := ⟨rfl, rfl⟩

/-- Acts 8:26 (Pym 134, 11431). -/
def v0_278 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Eta, .Mu, .Beta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Zeta, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 134 ∧ verseTotal .Greek v0_278 = 11431 := ⟨rfl, rfl⟩

/-- Acts 8:27 (Pym 136, 14460). -/
def v0_279 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Iota, .Theta, .Iota, .Omicron, .Psi],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Nu, .Delta, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Theta, .Iota, .Omicron, .Pi, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Zeta, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 136 ∧ verseTotal .Greek v0_279 = 14460 := ⟨rfl, rfl⟩

/-- Acts 8:28 (Pym 75, 9081). -/
def v0_280 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Tau, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 75 ∧ verseTotal .Greek v0_280 = 9081 := ⟨rfl, rfl⟩

/-- Acts 8:29 (Pym 57, 8152). -/
def v0_281 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 57 ∧ verseTotal .Greek v0_281 = 8152 := ⟨rfl, rfl⟩

/-- Acts 8:30 (Pym 99, 10999). -/
def v0_282 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Gamma, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 99 ∧ verseTotal .Greek v0_282 = 10999 := ⟨rfl, rfl⟩

/-- Acts 8:31 (Pym 88, 7854). -/
def v0_283 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Eta, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 88 ∧ verseTotal .Greek v0_283 = 7854 := ⟨rfl, rfl⟩

/-- Acts 8:32 (Pym 129, 17841). -/
def v0_284 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Omicron, .Chi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Phi, .Alpha, .Gamma, .Eta, .Nu],
    [.Eta, .Chi, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Phi, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 129 ∧ verseTotal .Greek v0_284 = 17841 := ⟨rfl, rfl⟩

/-- Acts 8:33 (Pym 85, 10041). -/
def v0_285 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Theta, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 85 ∧ verseTotal .Greek v0_285 = 10041 := ⟨rfl, rfl⟩

/-- Acts 8:34 (Pym 98, 12377). -/
def v0_286 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 98 ∧ verseTotal .Greek v0_286 = 12377 := ⟨rfl, rfl⟩

/-- Acts 8:35 (Pym 85, 10535). -/
def v0_287 : VerseOf .Greek := [
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 85 ∧ verseTotal .Greek v0_287 = 10535 := ⟨rfl, rfl⟩

/-- Acts 8:36 (Pym 85, 11652). -/
def v0_288 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Tau, .Iota],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 85 ∧ verseTotal .Greek v0_288 = 11652 := ⟨rfl, rfl⟩

/-- Acts 8:38 (Pym 94, 10191). -/
def v0_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 94 ∧ verseTotal .Greek v0_289 = 10191 := ⟨rfl, rfl⟩

/-- Acts 8:39 (Pym 115, 14250). -/
def v0_290 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Rho, .Pi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 115 ∧ verseTotal .Greek v0_290 = 14250 := ⟨rfl, rfl⟩

/-- Acts 8:40 (Pym 95, 9686). -/
def v0_291 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Zeta, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 95 ∧ verseTotal .Greek v0_291 = 9686 := ⟨rfl, rfl⟩

/-- Acts 9:1 (Pym 76, 10569). -/
def v0_292 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Mu, .Pi, .Nu, .Epsilon, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 76 ∧ verseTotal .Greek v0_292 = 10569 := ⟨rfl, rfl⟩

/-- Acts 9:2 (Pym 126, 13553). -/
def v0_293 : VerseOf .Greek := [
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 126 ∧ verseTotal .Greek v0_293 = 13553 := ⟨rfl, rfl⟩

/-- Acts 9:3 (Pym 87, 11675). -/
def v0_294 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Xi, .Alpha, .Iota, .Phi, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Sigma, .Tau, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 87 ∧ verseTotal .Greek v0_294 = 11675 := ⟨rfl, rfl⟩

/-- Acts 9:4 (Pym 62, 8907). -/
def v0_295 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 62 ∧ verseTotal .Greek v0_295 = 8907 := ⟨rfl, rfl⟩

/-- Acts 9:5 (Pym 44, 4828). -/
def v0_296 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 44 ∧ verseTotal .Greek v0_296 = 4828 := ⟨rfl, rfl⟩

/-- Acts 9:6 (Pym 64, 3491). -/
def v0_297 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Tau, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 64 ∧ verseTotal .Greek v0_297 = 3491 := ⟨rfl, rfl⟩

/-- Acts 9:7 (Pym 82, 10066). -/
def v0_298 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Delta, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 82 ∧ verseTotal .Greek v0_298 = 10066 := ⟨rfl, rfl⟩

/-- Acts 9:8 (Pym 104, 12581). -/
def v0_299 : VerseOf .Greek := [
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 104 ∧ verseTotal .Greek v0_299 = 12581 := ⟨rfl, rfl⟩

/-- Acts 9:9 (Pym 45, 3787). -/
def v0_300 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Nu]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 45 ∧ verseTotal .Greek v0_300 = 3787 := ⟨rfl, rfl⟩

/-- Acts 9:10 (Pym 96, 8186). -/
def v0_301 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 96 ∧ verseTotal .Greek v0_301 = 8186 := ⟨rfl, rfl⟩

/-- Acts 9:11 (Pym 124, 12031). -/
def v0_302 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Rho, .Upsilon, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Alpha, .Rho, .Sigma, .Epsilon, .Alpha],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 124 ∧ verseTotal .Greek v0_302 = 12031 := ⟨rfl, rfl⟩

/-- Acts 9:12 (Pym 79, 7077). -/
def v0_303 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Eta]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 79 ∧ verseTotal .Greek v0_303 = 7077 := ⟨rfl, rfl⟩

/-- Acts 9:13 (Pym 96, 9134). -/
def v0_304 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 96 ∧ verseTotal .Greek v0_304 = 9134 := ⟨rfl, rfl⟩

/-- Acts 9:14 (Pym 73, 9736). -/
def v0_305 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Delta, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 73 ∧ verseTotal .Greek v0_305 = 9736 := ⟨rfl, rfl⟩

/-- Acts 9:15 (Pym 117, 14684). -/
def v0_306 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 117 ∧ verseTotal .Greek v0_306 = 14684 := ⟨rfl, rfl⟩

/-- Acts 9:16 (Pym 53, 7774). -/
def v0_307 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Sigma, .Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 53 ∧ verseTotal .Greek v0_307 = 7774 := ⟨rfl, rfl⟩

/-- Acts 9:17 (Pym 166, 16061). -/
def v0_308 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Eta],
    [.Eta, .Rho, .Chi, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 166 ∧ verseTotal .Greek v0_308 = 16061 := ⟨rfl, rfl⟩

/-- Acts 9:18 (Pym 75, 9730). -/
def v0_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Pi, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 75 ∧ verseTotal .Greek v0_309 = 9730 := ⟨rfl, rfl⟩

/-- Acts 9:19 (Pym 66, 8649). -/
def v0_310 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Epsilon, .Nu, .Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 66 ∧ verseTotal .Greek v0_310 = 8649 := ⟨rfl, rfl⟩

/-- Acts 9:20 (Pym 68, 9819). -/
def v0_311 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 68 ∧ verseTotal .Greek v0_311 = 9819 := ⟨rfl, rfl⟩

/-- Acts 9:21 (Pym 163, 18474). -/
def v0_312 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Rho, .Theta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 163 ∧ verseTotal .Greek v0_312 = 18474 := ⟨rfl, rfl⟩

/-- Acts 9:22 (Pym 108, 15082). -/
def v0_313 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Upsilon, .Nu, .Nu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Zeta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 108 ∧ verseTotal .Greek v0_313 = 15082 := ⟨rfl, rfl⟩

/-- Acts 9:23 (Pym 63, 6188). -/
def v0_314 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 63 ∧ verseTotal .Greek v0_314 = 6188 := ⟨rfl, rfl⟩

/-- Acts 9:24 (Pym 89, 13362). -/
def v0_315 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 89 ∧ verseTotal .Greek v0_315 = 13362 := ⟨rfl, rfl⟩

/-- Acts 9:25 (Pym 74, 8874). -/
def v0_316 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Iota, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Pi, .Upsilon, .Rho, .Iota, .Delta, .Iota]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 74 ∧ verseTotal .Greek v0_316 = 8874 := ⟨rfl, rfl⟩

/-- Acts 9:26 (Pym 109, 9680). -/
def v0_317 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 109 ∧ verseTotal .Greek v0_317 = 9680 := ⟨rfl, rfl⟩

/-- Acts 9:27 (Pym 158, 18441). -/
def v0_318 : VerseOf .Greek := [
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 158 ∧ verseTotal .Greek v0_318 = 18441 := ⟨rfl, rfl⟩

/-- Acts 9:28 (Pym 91, 9923). -/
def v0_319 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 91 ∧ verseTotal .Greek v0_319 = 9923 := ⟨rfl, rfl⟩

/-- Acts 9:29 (Pym 64, 6042). -/
def v0_320 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 64 ∧ verseTotal .Greek v0_320 = 6042 := ⟨rfl, rfl⟩

/-- Acts 9:30 (Pym 77, 5907). -/
def v0_321 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Rho, .Sigma, .Omicron, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 77 ∧ verseTotal .Greek v0_321 = 5907 := ⟨rfl, rfl⟩

/-- Acts 9:31 (Pym 152, 14375). -/
def v0_322 : VerseOf .Greek := [
    [.Eta],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Omega],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 152 ∧ verseTotal .Greek v0_322 = 14375 := ⟨rfl, rfl⟩

/-- Acts 9:32 (Pym 82, 8768). -/
def v0_323 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Upsilon, .Delta, .Delta, .Alpha]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 82 ∧ verseTotal .Greek v0_323 = 8768 := ⟨rfl, rfl⟩

/-- Acts 9:33 (Pym 87, 8399). -/
def v0_324 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Iota, .Nu, .Epsilon, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 87 ∧ verseTotal .Greek v0_324 = 8399 := ⟨rfl, rfl⟩

/-- Acts 9:34 (Pym 83, 11519). -/
def v0_325 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Nu, .Epsilon, .Alpha],
    [.Iota, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 83 ∧ verseTotal .Greek v0_325 = 11519 := ⟨rfl, rfl⟩

/-- Acts 9:35 (Pym 79, 8382). -/
def v0_326 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Upsilon, .Delta, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Rho, .Omega, .Nu, .Alpha],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 79 ∧ verseTotal .Greek v0_326 = 8382 := ⟨rfl, rfl⟩

/-- Acts 9:36 (Pym 108, 9499). -/
def v0_327 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Iota, .Omicron, .Pi, .Pi, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Rho, .Iota, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Alpha, .Beta, .Iota, .Theta, .Alpha],
    [.Eta],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Omicron, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 108 ∧ verseTotal .Greek v0_327 = 9499 := ⟨rfl, rfl⟩

/-- Acts 9:37 (Pym 85, 7795). -/
def v0_328 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omega, .Omega]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 85 ∧ verseTotal .Greek v0_328 = 7795 := ⟨rfl, rfl⟩

/-- Acts 9:38 (Pym 129, 13524). -/
def v0_329 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Lambda, .Upsilon, .Delta, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Pi, .Pi, .Eta],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Omicron, .Kappa, .Nu, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 129 ∧ verseTotal .Greek v0_329 = 13524 := ⟨rfl, rfl⟩

/-- Acts 9:39 (Pym 163, 16908). -/
def v0_330 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omega, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Chi, .Eta, .Rho, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha],
    [.Eta],
    [.Delta, .Omicron, .Rho, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 163 ∧ verseTotal .Greek v0_330 = 16908 := ⟨rfl, rfl⟩

/-- Acts 9:40 (Pym 148, 15615). -/
def v0_331 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Alpha, .Beta, .Iota, .Theta, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 148 ∧ verseTotal .Greek v0_331 = 15615 := ⟨rfl, rfl⟩

/-- Acts 9:41 (Pym 79, 11315). -/
def v0_332 : VerseOf .Greek := [
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 79 ∧ verseTotal .Greek v0_332 = 11315 := ⟨rfl, rfl⟩

/-- Acts 9:42 (Pym 63, 5951). -/
def v0_333 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 63 ∧ verseTotal .Greek v0_333 = 5951 := ⟨rfl, rfl⟩

/-- Acts 9:43 (Pym 54, 3881). -/
def v0_334 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Omicron, .Pi, .Pi, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota, .Nu, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Beta, .Upsilon, .Rho, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 54 ∧ verseTotal .Greek v0_334 = 3881 := ⟨rfl, rfl⟩

/-- Acts 10:1 (Pym 78, 6374). -/
def v0_335 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Iota, .Tau, .Alpha, .Lambda, .Iota, .Kappa, .Eta, .SigmaFinal]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 78 ∧ verseTotal .Greek v0_335 = 6374 := ⟨rfl, rfl⟩

/-- Acts 10:2 (Pym 100, 13880). -/
def v0_336 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 100 ∧ verseTotal .Greek v0_336 = 13880 := ⟨rfl, rfl⟩

/-- Acts 10:3 (Pym 103, 11452). -/
def v0_337 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Epsilon]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 103 ∧ verseTotal .Greek v0_337 = 11452 := ⟨rfl, rfl⟩

/-- Acts 10:4 (Pym 132, 13979). -/
def v0_338 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 132 ∧ verseTotal .Greek v0_338 = 13979 := ⟨rfl, rfl⟩

/-- Acts 10:5 (Pym 69, 6517). -/
def v0_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 69 ∧ verseTotal .Greek v0_339 = 6517 := ⟨rfl, rfl⟩

/-- Acts 10:6 (Pym 57, 6017). -/
def v0_340 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota, .Nu, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Beta, .Upsilon, .Rho, .Sigma, .Epsilon, .Iota],
    [.Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 57 ∧ verseTotal .Greek v0_340 = 6017 := ⟨rfl, rfl⟩

/-- Acts 10:7 (Pym 91, 16711). -/
def v0_341 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Eta],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 91 ∧ verseTotal .Greek v0_341 = 16711 := ⟨rfl, rfl⟩

/-- Acts 10:8 (Pym 55, 5023). -/
def v0_342 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .Nu]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 55 ∧ verseTotal .Greek v0_342 = 5023 := ⟨rfl, rfl⟩

/-- Acts 10:9 (Pym 97, 10675). -/
def v0_343 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Delta, .Omicron, .Iota, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Tau, .Eta, .Nu]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 97 ∧ verseTotal .Greek v0_343 = 10675 := ⟨rfl, rfl⟩

/-- Acts 10:10 (Pym 81, 8204). -/
def v0_344 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 81 ∧ verseTotal .Greek v0_344 = 8204 := ⟨rfl, rfl⟩

/-- Acts 10:11 (Pym 99, 9382). -/
def v0_345 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Theta, .Omicron, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 99 ∧ verseTotal .Greek v0_345 = 9382 := ⟨rfl, rfl⟩

/-- Acts 10:12 (Pym 61, 7276). -/
def v0_346 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Omicron, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Pi, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 61 ∧ verseTotal .Greek v0_346 = 7276 := ⟨rfl, rfl⟩

/-- Acts 10:13 (Pym 47, 5610). -/
def v0_347 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Phi, .Omega, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Epsilon],
    [.Theta, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 47 ∧ verseTotal .Greek v0_347 = 5610 := ⟨rfl, rfl⟩

/-- Acts 10:14 (Pym 64, 5539). -/
def v0_348 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Alpha, .Mu, .Omega, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 64 ∧ verseTotal .Greek v0_348 = 5539 := ⟨rfl, rfl⟩

/-- Acts 10:15 (Pym 57, 6164). -/
def v0_349 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 57 ∧ verseTotal .Greek v0_349 = 6164 := ⟨rfl, rfl⟩

/-- Acts 10:16 (Pym 59, 6629). -/
def v0_350 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 59 ∧ verseTotal .Greek v0_350 = 6629 := ⟨rfl, rfl⟩

/-- Acts 10:17 (Pym 140, 16033). -/
def v0_351 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Eta, .Pi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 140 ∧ verseTotal .Greek v0_351 = 16033 := ⟨rfl, rfl⟩

/-- Acts 10:18 (Pym 66, 6673). -/
def v0_352 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon],
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 66 ∧ verseTotal .Greek v0_352 = 6673 := ⟨rfl, rfl⟩

/-- Acts 10:19 (Pym 78, 10020). -/
def v0_353 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 78 ∧ verseTotal .Greek v0_353 = 10020 := ⟨rfl, rfl⟩

/-- Acts 10:20 (Pym 77, 7887). -/
def v0_354 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 77 ∧ verseTotal .Greek v0_354 = 7887 := ⟨rfl, rfl⟩

/-- Acts 10:21 (Pym 74, 6930). -/
def v0_355 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 74 ∧ verseTotal .Greek v0_355 = 6930 := ⟨rfl, rfl⟩

/-- Acts 10:22 (Pym 183, 20599). -/
def v0_356 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Omicron, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 183 ∧ verseTotal .Greek v0_356 = 20599 := ⟨rfl, rfl⟩

/-- Acts 10:23 (Pym 108, 13900). -/
def v0_357 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 108 ∧ verseTotal .Greek v0_357 = 13900 := ⟨rfl, rfl⟩

/-- Acts 10:24 (Pym 120, 12990). -/
def v0_358 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 120 ∧ verseTotal .Greek v0_358 = 12990 := ⟨rfl, rfl⟩

/-- Acts 10:25 (Pym 85, 10848). -/
def v0_359 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 85 ∧ verseTotal .Greek v0_359 = 10848 := ⟨rfl, rfl⟩

/-- Acts 10:26 (Pym 57, 6488). -/
def v0_360 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 57 ∧ verseTotal .Greek v0_360 = 6488 := ⟨rfl, rfl⟩

/-- Acts 10:27 (Pym 55, 6863). -/
def v0_361 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Mu, .Iota, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 55 ∧ verseTotal .Greek v0_361 = 6863 := ⟨rfl, rfl⟩

/-- Acts 10:28 (Pym 139, 14069). -/
def v0_362 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Theta, .Epsilon, .Mu, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Phi, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Mu, .Omicron, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 139 ∧ verseTotal .Greek v0_362 = 14069 := ⟨rfl, rfl⟩

/-- Acts 10:29 (Pym 70, 7336). -/
def v0_363 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Nu, .Tau, .Iota, .Rho, .Rho, .Eta, .Tau, .Omega, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 70 ∧ verseTotal .Greek v0_363 = 7336 := ⟨rfl, rfl⟩

/-- Acts 10:30 (Pym 127, 15398). -/
def v0_364 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Alpha]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 127 ∧ verseTotal .Greek v0_364 = 15398 := ⟨rfl, rfl⟩

/-- Acts 10:31 (Pym 80, 8534). -/
def v0_365 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota],
    [.Kappa, .Omicron, .Rho, .Nu, .Eta, .Lambda, .Iota, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 80 ∧ verseTotal .Greek v0_365 = 8534 := ⟨rfl, rfl⟩

/-- Acts 10:32 (Pym 104, 10625). -/
def v0_366 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Beta, .Upsilon, .Rho, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 104 ∧ verseTotal .Greek v0_366 = 10625 := ⟨rfl, rfl⟩

/-- Acts 10:33 (Pym 133, 16094). -/
def v0_367 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Sigma, .Upsilon],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 133 ∧ verseTotal .Greek v0_367 = 16094 := ⟨rfl, rfl⟩

/-- Acts 10:34 (Pym 81, 7058). -/
def v0_368 : VerseOf .Greek := [
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 81 ∧ verseTotal .Greek v0_368 = 7058 := ⟨rfl, rfl⟩

/-- Acts 10:35 (Pym 71, 7004). -/
def v0_369 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 71 ∧ verseTotal .Greek v0_369 = 7004 := ⟨rfl, rfl⟩

/-- Acts 10:36 (Pym 94, 10267). -/
def v0_370 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 94 ∧ verseTotal .Greek v0_370 = 10267 := ⟨rfl, rfl⟩

/-- Acts 10:37 (Pym 98, 8108). -/
def v0_371 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 98 ∧ verseTotal .Greek v0_371 = 8108 := ⟨rfl, rfl⟩

/-- Acts 10:38 (Pym 149, 18462). -/
def v0_372 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Omicron, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Epsilon, .Rho, .Gamma, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 149 ∧ verseTotal .Greek v0_372 = 18462 := ⟨rfl, rfl⟩

/-- Acts 10:39 (Pym 97, 11833). -/
def v0_373 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Eta],
    [.Chi, .Omega, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 97 ∧ verseTotal .Greek v0_373 = 11833 := ⟨rfl, rfl⟩

/-- Acts 10:40 (Pym 58, 5528). -/
def v0_374 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 58 ∧ verseTotal .Greek v0_374 = 5528 := ⟨rfl, rfl⟩

/-- Acts 10:41 (Pym 124, 15929). -/
def v0_375 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Omicron, .Tau, .Omicron, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Iota, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 124 ∧ verseTotal .Greek v0_375 = 15929 := ⟨rfl, rfl⟩

/-- Acts 10:42 (Pym 101, 13207). -/
def v0_376 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Omega, .Rho, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 101 ∧ verseTotal .Greek v0_376 = 13207 := ⟨rfl, rfl⟩

/-- Acts 10:43 (Pym 97, 13553). -/
def v0_377 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 97 ∧ verseTotal .Greek v0_377 = 13553 := ⟨rfl, rfl⟩

/-- Acts 10:44 (Pym 86, 10226). -/
def v0_378 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 86 ∧ verseTotal .Greek v0_378 = 10226 := ⟨rfl, rfl⟩

/-- Acts 10:45 (Pym 97, 11489). -/
def v0_379 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Eta],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Epsilon, .Chi, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 97 ∧ verseTotal .Greek v0_379 = 11489 := ⟨rfl, rfl⟩

/-- Acts 10:46 (Pym 71, 9495). -/
def v0_380 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 71 ∧ verseTotal .Greek v0_380 = 9495 := ⟨rfl, rfl⟩

/-- Acts 10:47 (Pym 88, 11545). -/
def v0_381 : VerseOf .Greek := [
    [.Mu, .Eta, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 88 ∧ verseTotal .Greek v0_381 = 11545 := ⟨rfl, rfl⟩

/-- Acts 10:48 (Pym 89, 11075). -/
def v0_382 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 89 ∧ verseTotal .Greek v0_382 = 11075 := ⟨rfl, rfl⟩

/-- Acts 11:1 (Pym 89, 7507). -/
def v0_383 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 89 ∧ verseTotal .Greek v0_383 = 7507 := ⟨rfl, rfl⟩

/-- Acts 11:2 (Pym 62, 5162). -/
def v0_384 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Delta, .Iota, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 62 ∧ verseTotal .Greek v0_384 = 5162 := ⟨rfl, rfl⟩

/-- Acts 11:3 (Pym 65, 7072). -/
def v0_385 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 65 ∧ verseTotal .Greek v0_385 = 7072 := ⟨rfl, rfl⟩

/-- Acts 11:4 (Pym 44, 4227). -/
def v0_386 : VerseOf .Greek := [
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 44 ∧ verseTotal .Greek v0_386 = 4227 := ⟨rfl, rfl⟩

/-- Acts 11:5 (Pym 141, 13005). -/
def v0_387 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Eta, .Mu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Iota, .Omicron, .Pi, .Pi, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron, .Theta, .Omicron, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 141 ∧ verseTotal .Greek v0_387 = 13005 := ⟨rfl, rfl⟩

/-- Acts 11:6 (Pym 90, 7984). -/
def v0_388 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Omicron, .Delta, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Theta, .Eta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Pi, .Epsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 90 ∧ verseTotal .Greek v0_388 = 7984 := ⟨rfl, rfl⟩

/-- Acts 11:7 (Pym 51, 5845). -/
def v0_389 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Epsilon],
    [.Theta, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 51 ∧ verseTotal .Greek v0_389 = 5845 := ⟨rfl, rfl⟩

/-- Acts 11:8 (Pym 67, 6019). -/
def v0_390 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Delta, .Alpha, .Mu, .Omega, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 67 ∧ verseTotal .Greek v0_390 = 6019 := ⟨rfl, rfl⟩

/-- Acts 11:9 (Pym 62, 6819). -/
def v0_391 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 62 ∧ verseTotal .Greek v0_391 = 6819 := ⟨rfl, rfl⟩

/-- Acts 11:10 (Pym 57, 4857). -/
def v0_392 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 57 ∧ verseTotal .Greek v0_392 = 4857 := ⟨rfl, rfl⟩

/-- Acts 11:11 (Pym 84, 6079). -/
def v0_393 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 84 ∧ verseTotal .Greek v0_393 = 6079 := ⟨rfl, rfl⟩

/-- Acts 11:12 (Pym 115, 8724). -/
def v0_394 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Alpha],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Xi],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 115 ∧ verseTotal .Greek v0_394 = 8724 := ⟨rfl, rfl⟩

/-- Acts 11:13 (Pym 125, 12186). -/
def v0_395 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Pi, .Pi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 125 ∧ verseTotal .Greek v0_395 = 12186 := ⟨rfl, rfl⟩

/-- Acts 11:14 (Pym 49, 5241). -/
def v0_396 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Eta],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 49 ∧ verseTotal .Greek v0_396 = 5241 := ⟨rfl, rfl⟩

/-- Acts 11:15 (Pym 73, 7787). -/
def v0_397 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Eta]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 73 ∧ verseTotal .Greek v0_397 = 7787 := ⟨rfl, rfl⟩

/-- Acts 11:16 (Pym 95, 10766). -/
def v0_398 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 95 ∧ verseTotal .Greek v0_398 = 10766 := ⟨rfl, rfl⟩

/-- Acts 11:17 (Pym 111, 14632). -/
def v0_399 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Iota, .Sigma, .Eta, .Nu],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 111 ∧ verseTotal .Greek v0_399 = 14632 := ⟨rfl, rfl⟩
