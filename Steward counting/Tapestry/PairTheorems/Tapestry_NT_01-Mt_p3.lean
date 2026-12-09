/-!
# The Tapestry — NT 01-Mt, part 3 of 3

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


/-- Matthew 23:30 (Pym 87, 12581). -/
def v2_0 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v2_0_pair : verseCount .Greek v2_0 = 87 ∧ verseTotal .Greek v2_0 = 12581 := ⟨rfl, rfl⟩

/-- Matthew 23:31 (Pym 58, 10737). -/
def v2_1 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v2_1_pair : verseCount .Greek v2_1 = 58 ∧ verseTotal .Greek v2_1 = 10737 := ⟨rfl, rfl⟩

/-- Matthew 23:32 (Pym 39, 6921). -/
def v2_2 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_2_pair : verseCount .Greek v2_2 = 39 ∧ verseTotal .Greek v2_2 = 6921 := ⟨rfl, rfl⟩

/-- Matthew 23:33 (Pym 53, 7881). -/
def v2_3 : VerseOf .Greek := [
    [.Omicron, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Iota, .Delta, .Nu, .Omega, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Phi, .Upsilon, .Gamma, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v2_3_pair : verseCount .Greek v2_3 = 53 ∧ verseTotal .Greek v2_3 = 7881 := ⟨rfl, rfl⟩

/-- Matthew 23:34 (Pym 161, 23360). -/
def v2_4 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omega, .Xi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v2_4_pair : verseCount .Greek v2_4 = 161 ∧ verseTotal .Greek v2_4 = 23360 := ⟨rfl, rfl⟩

/-- Matthew 23:35 (Pym 152, 19698). -/
def v2_5 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Chi, .Upsilon, .Nu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Epsilon, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Rho, .Alpha, .Chi, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Epsilon, .Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_5_pair : verseCount .Greek v2_5 = 152 ∧ verseTotal .Greek v2_5 = 19698 := ⟨rfl, rfl⟩

/-- Matthew 23:36 (Pym 44, 4580). -/
def v2_6 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v2_6_pair : verseCount .Greek v2_6 = 44 ∧ verseTotal .Greek v2_6 = 4580 := ⟨rfl, rfl⟩

/-- Matthew 23:37 (Pym 187, 19615). -/
def v2_7 : VerseOf .Greek := [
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
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Rho, .Nu, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Omicron, .Sigma, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v2_7_pair : verseCount .Greek v2_7 = 187 ∧ verseTotal .Greek v2_7 = 19615 := ⟨rfl, rfl⟩

/-- Matthew 23:38 (Pym 31, 3964). -/
def v2_8 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v2_8_pair : verseCount .Greek v2_8 = 31 ∧ verseTotal .Greek v2_8 = 3964 := ⟨rfl, rfl⟩

/-- Matthew 23:39 (Pym 75, 7975). -/
def v2_9 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Mu, .Epsilon],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_9_pair : verseCount .Greek v2_9 = 75 ∧ verseTotal .Greek v2_9 = 7975 := ⟨rfl, rfl⟩

/-- Matthew 24:1 (Pym 96, 10784). -/
def v2_10 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v2_10_pair : verseCount .Greek v2_10 = 96 ∧ verseTotal .Greek v2_10 = 10784 := ⟨rfl, rfl⟩

/-- Matthew 24:2 (Pym 97, 9941). -/
def v2_11 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta],
    [.Omega, .Delta, .Epsilon],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_11_pair : verseCount .Greek v2_11 = 97 ∧ verseTotal .Greek v2_11 = 9941 := ⟨rfl, rfl⟩

/-- Matthew 24:3 (Pym 148, 17661). -/
def v2_12 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_12_pair : verseCount .Greek v2_12 = 148 ∧ verseTotal .Greek v2_12 = 17661 := ⟨rfl, rfl⟩

/-- Matthew 24:4 (Pym 54, 4628). -/
def v2_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Eta]
  ]
theorem v2_13_pair : verseCount .Greek v2_13 = 54 ∧ verseTotal .Greek v2_13 = 4628 := ⟨rfl, rfl⟩

/-- Matthew 24:5 (Pym 78, 8807). -/
def v2_14 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v2_14_pair : verseCount .Greek v2_14 = 78 ∧ verseTotal .Greek v2_14 = 8807 := ⟨rfl, rfl⟩

/-- Matthew 24:6 (Pym 89, 7770). -/
def v2_15 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Theta, .Rho, .Omicron, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_15_pair : verseCount .Greek v2_15 = 89 ∧ verseTotal .Greek v2_15 = 7770 := ⟨rfl, rfl⟩

/-- Matthew 24:7 (Pym 85, 5042). -/
def v2_16 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Lambda, .Iota, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_16_pair : verseCount .Greek v2_16 = 85 ∧ verseTotal .Greek v2_16 = 5042 := ⟨rfl, rfl⟩

/-- Matthew 24:8 (Pym 22, 3866). -/
def v2_17 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Rho, .Chi, .Eta],
    [.Omega, .Delta, .Iota, .Nu, .Omega, .Nu]
  ]
theorem v2_17_pair : verseCount .Greek v2_17 = 22 ∧ verseTotal .Greek v2_17 = 3866 := ⟨rfl, rfl⟩

/-- Matthew 24:9 (Pym 97, 12555). -/
def v2_18 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_18_pair : verseCount .Greek v2_18 = 97 ∧ verseTotal .Greek v2_18 = 12555 := ⟨rfl, rfl⟩

/-- Matthew 24:10 (Pym 74, 6864). -/
def v2_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_19_pair : verseCount .Greek v2_19 = 74 ∧ verseTotal .Greek v2_19 = 6864 := ⟨rfl, rfl⟩

/-- Matthew 24:11 (Pym 55, 5340). -/
def v2_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_20_pair : verseCount .Greek v2_20 = 55 ∧ verseTotal .Greek v2_20 = 5340 := ⟨rfl, rfl⟩

/-- Matthew 24:12 (Pym 53, 5589). -/
def v2_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Psi, .Upsilon, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v2_21_pair : verseCount .Greek v2_21 = 53 ∧ verseTotal .Greek v2_21 = 5589 := ⟨rfl, rfl⟩

/-- Matthew 24:13 (Pym 34, 4328). -/
def v2_22 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_22_pair : verseCount .Greek v2_22 = 34 ∧ verseTotal .Greek v2_22 = 4328 := ⟨rfl, rfl⟩

/-- Matthew 24:14 (Pym 106, 10190). -/
def v2_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_23_pair : verseCount .Greek v2_23 = 106 ∧ verseTotal .Greek v2_23 = 10190 := ⟨rfl, rfl⟩

/-- Matthew 24:15 (Pym 94, 13931). -/
def v2_24 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Alpha, .Nu, .Iota, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Nu],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Omega]
  ]
theorem v2_24_pair : verseCount .Greek v2_24 = 94 ∧ verseTotal .Greek v2_24 = 13931 := ⟨rfl, rfl⟩

/-- Matthew 24:16 (Pym 35, 4452). -/
def v2_25 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Eta]
  ]
theorem v2_25_pair : verseCount .Greek v2_25 = 35 ∧ verseTotal .Greek v2_25 = 4452 := ⟨rfl, rfl⟩

/-- Matthew 24:17 (Pym 46, 6251). -/
def v2_26 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Tau, .Omega],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_26_pair : verseCount .Greek v2_26 = 46 ∧ verseTotal .Greek v2_26 = 6251 := ⟨rfl, rfl⟩

/-- Matthew 24:18 (Pym 48, 8003). -/
def v2_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Omega],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_27_pair : verseCount .Greek v2_27 = 48 ∧ verseTotal .Greek v2_27 = 8003 := ⟨rfl, rfl⟩

/-- Matthew 24:19 (Pym 65, 5865). -/
def v2_28 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Lambda, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_28_pair : verseCount .Greek v2_28 = 65 ∧ verseTotal .Greek v2_28 = 5865 := ⟨rfl, rfl⟩

/-- Matthew 24:20 (Pym 53, 7516). -/
def v2_29 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Upsilon, .Gamma, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega]
  ]
theorem v2_29_pair : verseCount .Greek v2_29 = 53 ∧ verseTotal .Greek v2_29 = 7516 := ⟨rfl, rfl⟩

/-- Matthew 24:21 (Pym 72, 8512). -/
def v2_30 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omicron, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Delta],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_30_pair : verseCount .Greek v2_30 = 72 ∧ verseTotal .Greek v2_30 = 8512 := ⟨rfl, rfl⟩

/-- Matthew 24:22 (Pym 99, 7801). -/
def v2_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Omicron, .Beta, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Sigma, .Omega, .Theta, .Eta],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Omicron, .Beta, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v2_31_pair : verseCount .Greek v2_31 = 99 ∧ verseTotal .Greek v2_31 = 7801 := ⟨rfl, rfl⟩

/-- Matthew 24:23 (Pym 49, 7060). -/
def v2_32 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omega, .Delta, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v2_32_pair : verseCount .Greek v2_32 = 49 ∧ verseTotal .Greek v2_32 = 7060 := ⟨rfl, rfl⟩

/-- Matthew 24:24 (Pym 112, 13086). -/
def v2_33 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_33_pair : verseCount .Greek v2_33 = 112 ∧ verseTotal .Greek v2_33 = 13086 := ⟨rfl, rfl⟩

/-- Matthew 24:25 (Pym 17, 1378). -/
def v2_34 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v2_34_pair : verseCount .Greek v2_34 = 17 ∧ verseTotal .Greek v2_34 = 1378 := ⟨rfl, rfl⟩

/-- Matthew 24:26 (Pym 75, 8377). -/
def v2_35 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v2_35_pair : verseCount .Greek v2_35 = 75 ∧ verseTotal .Greek v2_35 = 8377 := ⟨rfl, rfl⟩

/-- Matthew 24:27 (Pym 93, 15019). -/
def v2_36 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v2_36_pair : verseCount .Greek v2_36 = 93 ∧ verseTotal .Greek v2_36 = 15019 := ⟨rfl, rfl⟩

/-- Matthew 24:28 (Pym 39, 4680). -/
def v2_37 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Epsilon, .Tau, .Omicron, .Iota]
  ]
theorem v2_37_pair : verseCount .Greek v2_37 = 39 ∧ verseTotal .Greek v2_37 = 4680 := ⟨rfl, rfl⟩

/-- Matthew 24:29 (Pym 156, 20351). -/
def v2_38 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Epsilon, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_38_pair : verseCount .Greek v2_38 = 156 ∧ verseTotal .Greek v2_38 = 20351 := ⟨rfl, rfl⟩

/-- Matthew 24:30 (Pym 172, 25565). -/
def v2_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Phi, .Alpha, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v2_39_pair : verseCount .Greek v2_39 = 172 ∧ verseTotal .Greek v2_39 = 25565 := ⟨rfl, rfl⟩

/-- Matthew 24:31 (Pym 132, 20550). -/
def v2_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_40_pair : verseCount .Greek v2_40 = 132 ∧ verseTotal .Greek v2_40 = 20550 := ⟨rfl, rfl⟩

/-- Matthew 24:32 (Pym 102, 10424). -/
def v2_41 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Eta, .Delta, .Eta],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Phi, .Upsilon, .Eta],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v2_41_pair : verseCount .Greek v2_41 = 102 ∧ verseTotal .Greek v2_41 = 10424 := ⟨rfl, rfl⟩

/-- Matthew 24:33 (Pym 63, 8402). -/
def v2_42 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Upsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_42_pair : verseCount .Greek v2_42 = 63 ∧ verseTotal .Greek v2_42 = 8402 := ⟨rfl, rfl⟩

/-- Matthew 24:34 (Pym 58, 6216). -/
def v2_43 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_43_pair : verseCount .Greek v2_43 = 58 ∧ verseTotal .Greek v2_43 = 6216 := ⟨rfl, rfl⟩

/-- Matthew 24:35 (Pym 52, 4733). -/
def v2_44 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v2_44_pair : verseCount .Greek v2_44 = 52 ∧ verseTotal .Greek v2_44 = 4733 := ⟨rfl, rfl⟩

/-- Matthew 24:36 (Pym 87, 8907). -/
def v2_45 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_45_pair : verseCount .Greek v2_45 = 87 ∧ verseTotal .Greek v2_45 = 8907 := ⟨rfl, rfl⟩

/-- Matthew 24:37 (Pym 59, 10175). -/
def v2_46 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omega, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v2_46_pair : verseCount .Greek v2_46 = 59 ∧ verseTotal .Greek v2_46 = 10175 := ⟨rfl, rfl⟩

/-- Matthew 24:38 (Pym 121, 13986). -/
def v2_47 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Upsilon, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Rho, .Omega, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Nu, .Omega, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Iota, .Beta, .Omega, .Tau, .Omicron, .Nu]
  ]
theorem v2_47_pair : verseCount .Greek v2_47 = 121 ∧ verseTotal .Greek v2_47 = 13986 := ⟨rfl, rfl⟩

/-- Matthew 24:39 (Pym 87, 12033). -/
def v2_48 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Lambda, .Upsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v2_48_pair : verseCount .Greek v2_48 = 87 ∧ verseTotal .Greek v2_48 = 12033 := ⟨rfl, rfl⟩

/-- Matthew 24:40 (Pym 52, 5754). -/
def v2_49 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_49_pair : verseCount .Greek v2_49 = 52 ∧ verseTotal .Greek v2_49 = 5754 := ⟨rfl, rfl⟩

/-- Matthew 24:41 (Pym 50, 5210). -/
def v2_50 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Upsilon, .Lambda, .Omega],
    [.Mu, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_50_pair : verseCount .Greek v2_50 = 50 ∧ verseTotal .Greek v2_50 = 5210 := ⟨rfl, rfl⟩

/-- Matthew 24:42 (Pym 52, 5880). -/
def v2_51 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_51_pair : verseCount .Greek v2_51 = 52 ∧ verseTotal .Greek v2_51 = 5880 := ⟨rfl, rfl⟩

/-- Matthew 24:43 (Pym 116, 10343). -/
def v2_52 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron],
    [.Delta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Omicron],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota, .Omicron, .Rho, .Upsilon, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_52_pair : verseCount .Greek v2_52 = 116 ∧ verseTotal .Greek v2_52 = 10343 := ⟨rfl, rfl⟩

/-- Matthew 24:44 (Pym 69, 8852). -/
def v2_53 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omega, .Rho, .Alpha],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_53_pair : verseCount .Greek v2_53 = 69 ∧ verseTotal .Greek v2_53 = 8852 := ⟨rfl, rfl⟩

/-- Matthew 24:45 (Pym 105, 13084). -/
def v2_54 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega]
  ]
theorem v2_54_pair : verseCount .Greek v2_54 = 105 ∧ verseTotal .Greek v2_54 = 13084 := ⟨rfl, rfl⟩

/-- Matthew 24:46 (Pym 61, 8180). -/
def v2_55 : VerseOf .Greek := [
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
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha]
  ]
theorem v2_55_pair : verseCount .Greek v2_55 = 61 ∧ verseTotal .Greek v2_55 = 8180 := ⟨rfl, rfl⟩

/-- Matthew 24:47 (Pym 57, 7781). -/
def v2_56 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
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
theorem v2_56_pair : verseCount .Greek v2_56 = 57 ∧ verseTotal .Greek v2_56 = 7781 := ⟨rfl, rfl⟩

/-- Matthew 24:48 (Pym 61, 5585). -/
def v2_57 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_57_pair : verseCount .Greek v2_57 = 61 ∧ verseTotal .Greek v2_57 = 5585 := ⟨rfl, rfl⟩

/-- Matthew 24:49 (Pym 66, 9261). -/
def v2_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Upsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v2_58_pair : verseCount .Greek v2_58 = 66 ∧ verseTotal .Greek v2_58 = 9261 := ⟨rfl, rfl⟩

/-- Matthew 24:50 (Pym 64, 7052). -/
def v2_59 : VerseOf .Greek := [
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
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota]
  ]
theorem v2_59_pair : verseCount .Greek v2_59 = 64 ∧ verseTotal .Greek v2_59 = 7052 := ⟨rfl, rfl⟩

/-- Matthew 24:51 (Pym 94, 12520). -/
def v2_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Chi, .Omicron, .Tau, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omega, .Nu],
    [.Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v2_60_pair : verseCount .Greek v2_60 = 94 ∧ verseTotal .Greek v2_60 = 12520 := ⟨rfl, rfl⟩

/-- Matthew 25:1 (Pym 109, 13131). -/
def v2_61 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_61_pair : verseCount .Greek v2_61 = 109 ∧ verseTotal .Greek v2_61 = 13131 := ⟨rfl, rfl⟩

/-- Matthew 25:2 (Pym 39, 4596). -/
def v2_62 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Omega, .Rho, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota]
  ]
theorem v2_62_pair : verseCount .Greek v2_62 = 39 ∧ verseTotal .Greek v2_62 = 4596 := ⟨rfl, rfl⟩

/-- Matthew 25:3 (Pym 58, 6613). -/
def v2_63 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omega, .Rho, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v2_63_pair : verseCount .Greek v2_63 = 58 ∧ verseTotal .Greek v2_63 = 6613 := ⟨rfl, rfl⟩

/-- Matthew 25:4 (Pym 59, 6189). -/
def v2_64 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Omega, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_64_pair : verseCount .Greek v2_64 = 59 ∧ verseTotal .Greek v2_64 = 6189 := ⟨rfl, rfl⟩

/-- Matthew 25:5 (Pym 49, 5730). -/
def v2_65 : VerseOf .Greek := [
    [.Chi, .Rho, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Upsilon, .Sigma, .Tau, .Alpha, .Xi, .Alpha, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu]
  ]
theorem v2_65_pair : verseCount .Greek v2_65 = 49 ∧ verseTotal .Greek v2_65 = 5730 := ⟨rfl, rfl⟩

/-- Matthew 25:6 (Pym 64, 7119). -/
def v2_66 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_66_pair : verseCount .Greek v2_66 = 64 ∧ verseTotal .Greek v2_66 = 7119 := ⟨rfl, rfl⟩

/-- Matthew 25:7 (Pym 64, 4827). -/
def v2_67 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Sigma, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_67_pair : verseCount .Greek v2_67 = 64 ∧ verseTotal .Greek v2_67 = 4827 := ⟨rfl, rfl⟩

/-- Matthew 25:8 (Pym 77, 8484). -/
def v2_68 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Omega, .Rho, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Iota],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Sigma, .Beta, .Epsilon, .Nu, .Nu, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_68_pair : verseCount .Greek v2_68 = 77 ∧ verseTotal .Greek v2_68 = 8484 := ⟨rfl, rfl⟩

/-- Matthew 25:9 (Pym 109, 10142). -/
def v2_69 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Sigma, .Eta],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_69_pair : verseCount .Greek v2_69 = 109 ∧ verseTotal .Greek v2_69 = 10142 := ⟨rfl, rfl⟩

/-- Matthew 25:10 (Pym 96, 10369). -/
def v2_70 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Theta, .Upsilon, .Rho, .Alpha]
  ]
theorem v2_70_pair : verseCount .Greek v2_70 = 96 ∧ verseTotal .Greek v2_70 = 10369 := ⟨rfl, rfl⟩

/-- Matthew 25:11 (Pym 65, 5046). -/
def v2_71 : VerseOf .Greek := [
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v2_71_pair : verseCount .Greek v2_71 = 65 ∧ verseTotal .Greek v2_71 = 5046 := ⟨rfl, rfl⟩

/-- Matthew 25:12 (Pym 41, 3387). -/
def v2_72 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_72_pair : verseCount .Greek v2_72 = 41 ∧ verseTotal .Greek v2_72 = 3387 := ⟨rfl, rfl⟩

/-- Matthew 25:13 (Pym 45, 4734). -/
def v2_73 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu]
  ]
theorem v2_73_pair : verseCount .Greek v2_73 = 45 ∧ verseTotal .Greek v2_73 = 4734 := ⟨rfl, rfl⟩

/-- Matthew 25:14 (Pym 83, 11957). -/
def v2_74 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_74_pair : verseCount .Greek v2_74 = 83 ∧ verseTotal .Greek v2_74 = 11957 := ⟨rfl, rfl⟩

/-- Matthew 25:15 (Pym 80, 9567). -/
def v2_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Omega],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Delta, .Eta, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v2_75_pair : verseCount .Greek v2_75 = 80 ∧ verseTotal .Greek v2_75 = 9567 := ⟨rfl, rfl⟩

/-- Matthew 25:16 (Pym 66, 5905). -/
def v2_76 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Eta, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v2_76_pair : verseCount .Greek v2_76 = 66 ∧ verseTotal .Greek v2_76 = 5905 := ⟨rfl, rfl⟩

/-- Matthew 25:17 (Pym 29, 4479). -/
def v2_77 : VerseOf .Greek := [
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v2_77_pair : verseCount .Greek v2_77 = 29 ∧ verseTotal .Greek v2_77 = 4479 := ⟨rfl, rfl⟩

/-- Matthew 25:18 (Pym 62, 9194). -/
def v2_78 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omega, .Rho, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_78_pair : verseCount .Greek v2_78 = 62 ∧ verseTotal .Greek v2_78 = 9194 := ⟨rfl, rfl⟩

/-- Matthew 25:19 (Pym 71, 10186). -/
def v2_79 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_79_pair : verseCount .Greek v2_79 = 71 ∧ verseTotal .Greek v2_79 = 10186 := ⟨rfl, rfl⟩

/-- Matthew 25:20 (Pym 120, 10952). -/
def v2_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha]
  ]
theorem v2_80_pair : verseCount .Greek v2_80 = 120 ∧ verseTotal .Greek v2_80 = 10952 := ⟨rfl, rfl⟩

/-- Matthew 25:21 (Pym 105, 14110). -/
def v2_81 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_81_pair : verseCount .Greek v2_81 = 105 ∧ verseTotal .Greek v2_81 = 14110 := ⟨rfl, rfl⟩

/-- Matthew 25:22 (Pym 84, 7666). -/
def v2_82 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha]
  ]
theorem v2_82_pair : verseCount .Greek v2_82 = 84 ∧ verseTotal .Greek v2_82 = 7666 := ⟨rfl, rfl⟩

/-- Matthew 25:23 (Pym 105, 14110). -/
def v2_83 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omega],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_83_pair : verseCount .Greek v2_83 = 105 ∧ verseTotal .Greek v2_83 = 14110 := ⟨rfl, rfl⟩

/-- Matthew 25:24 (Pym 121, 14096). -/
def v2_84 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Sigma, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Nu],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v2_84_pair : verseCount .Greek v2_84 = 121 ∧ verseTotal .Greek v2_84 = 14096 := ⟨rfl, rfl⟩

/-- Matthew 25:25 (Pym 56, 6781). -/
def v2_85 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Eta],
    [.Iota, .Delta, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Omicron, .Nu]
  ]
theorem v2_85_pair : verseCount .Greek v2_85 = 56 ∧ verseTotal .Greek v2_85 = 6781 := ⟨rfl, rfl⟩

/-- Matthew 25:26 (Pym 107, 11150). -/
def v2_86 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Kappa, .Nu, .Eta, .Rho, .Epsilon],
    [.Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Epsilon, .Rho, .Iota, .Zeta, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Alpha]
  ]
theorem v2_86_pair : verseCount .Greek v2_86 = 107 ∧ verseTotal .Greek v2_86 = 11150 := ⟨rfl, rfl⟩

/-- Matthew 25:27 (Pym 78, 8470). -/
def v2_87 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Kappa, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Kappa, .Omega]
  ]
theorem v2_87_pair : verseCount .Greek v2_87 = 78 ∧ verseTotal .Greek v2_87 = 8470 := ⟨rfl, rfl⟩

/-- Matthew 25:28 (Pym 53, 6910). -/
def v2_88 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v2_88_pair : verseCount .Greek v2_88 = 53 ∧ verseTotal .Greek v2_88 = 6910 := ⟨rfl, rfl⟩

/-- Matthew 25:29 (Pym 81, 9580). -/
def v2_89 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_89_pair : verseCount .Greek v2_89 = 81 ∧ verseTotal .Greek v2_89 = 9580 := ⟨rfl, rfl⟩

/-- Matthew 25:30 (Pym 87, 10290). -/
def v2_90 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Chi, .Rho, .Epsilon, .Iota, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v2_90_pair : verseCount .Greek v2_90 = 87 ∧ verseTotal .Greek v2_90 = 10290 := ⟨rfl, rfl⟩

/-- Matthew 25:31 (Pym 95, 10810). -/
def v2_91 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_91_pair : verseCount .Greek v2_91 = 95 ∧ verseTotal .Greek v2_91 = 10810 := ⟨rfl, rfl⟩

/-- Matthew 25:32 (Pym 108, 13630). -/
def v2_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Zeta, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Iota, .Phi, .Omega, .Nu]
  ]
theorem v2_92_pair : verseCount .Greek v2_92 = 108 ∧ verseTotal .Greek v2_92 = 13630 := ⟨rfl, rfl⟩

/-- Matthew 25:33 (Pym 54, 7375). -/
def v2_93 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Iota, .Phi, .Iota, .Alpha],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_93_pair : verseCount .Greek v2_93 = 54 ∧ verseTotal .Greek v2_93 = 7375 := ⟨rfl, rfl⟩

/-- Matthew 25:34 (Pym 123, 12368). -/
def v2_94 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v2_94_pair : verseCount .Greek v2_94 = 123 ∧ verseTotal .Greek v2_94 = 12368 := ⟨rfl, rfl⟩

/-- Matthew 25:35 (Pym 75, 5828). -/
def v2_95 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Delta, .Iota, .Psi, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Xi, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v2_95_pair : verseCount .Greek v2_95 = 75 ∧ verseTotal .Greek v2_95 = 5828 := ⟨rfl, rfl⟩

/-- Matthew 25:36 (Pym 73, 5168). -/
def v2_96 : VerseOf .Greek := [
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Eta, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v2_96_pair : verseCount .Greek v2_96 = 73 ∧ verseTotal .Greek v2_96 = 5168 := ⟨rfl, rfl⟩

/-- Matthew 25:37 (Pym 98, 10259). -/
def v2_97 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Rho, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Delta, .Iota, .Psi, .Omega, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v2_97_pair : verseCount .Greek v2_97 = 98 ∧ verseTotal .Greek v2_97 = 10259 := ⟨rfl, rfl⟩

/-- Matthew 25:38 (Pym 56, 2999). -/
def v2_98 : VerseOf .Greek := [
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Xi, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v2_98_pair : verseCount .Greek v2_98 = 56 ∧ verseTotal .Greek v2_98 = 2999 := ⟨rfl, rfl⟩

/-- Matthew 25:39 (Pym 50, 3859). -/
def v2_99 : VerseOf .Greek := [
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Eta],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v2_99_pair : verseCount .Greek v2_99 = 50 ∧ verseTotal .Greek v2_99 = 3859 := ⟨rfl, rfl⟩

/-- Matthew 25:40 (Pym 106, 14551). -/
def v2_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v2_100_pair : verseCount .Greek v2_100 = 106 ∧ verseTotal .Greek v2_100 = 14551 := ⟨rfl, rfl⟩

/-- Matthew 25:41 (Pym 113, 14032). -/
def v2_101 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_101_pair : verseCount .Greek v2_101 = 113 ∧ verseTotal .Greek v2_101 = 14032 := ⟨rfl, rfl⟩

/-- Matthew 25:42 (Pym 57, 5266). -/
def v2_102 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Delta, .Iota, .Psi, .Eta, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v2_102_pair : verseCount .Greek v2_102 = 57 ∧ verseTotal .Greek v2_102 = 5266 := ⟨rfl, rfl⟩

/-- Matthew 25:43 (Pym 87, 7178). -/
def v2_103 : VerseOf .Greek := [
    [.Xi, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v2_103_pair : verseCount .Greek v2_103 = 87 ∧ verseTotal .Greek v2_103 = 7178 := ⟨rfl, rfl⟩

/-- Matthew 25:44 (Pym 117, 11041). -/
def v2_104 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu, .Tau, .Alpha],
    [.Eta],
    [.Delta, .Iota, .Psi, .Omega, .Nu, .Tau, .Alpha],
    [.Eta],
    [.Xi, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta],
    [.Eta],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v2_104_pair : verseCount .Greek v2_104 = 117 ∧ verseTotal .Greek v2_104 = 11041 := ⟨rfl, rfl⟩

/-- Matthew 25:45 (Pym 96, 13273). -/
def v2_105 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v2_105_pair : verseCount .Greek v2_105 = 96 ∧ verseTotal .Greek v2_105 = 13273 := ⟨rfl, rfl⟩

/-- Matthew 25:46 (Pym 62, 5905). -/
def v2_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v2_106_pair : verseCount .Greek v2_106 = 62 ∧ verseTotal .Greek v2_106 = 5905 := ⟨rfl, rfl⟩

/-- Matthew 26:1 (Pym 73, 8987). -/
def v2_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_107_pair : verseCount .Greek v2_107 = 73 ∧ verseTotal .Greek v2_107 = 8987 := ⟨rfl, rfl⟩

/-- Matthew 26:2 (Pym 82, 9681). -/
def v2_108 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_108_pair : verseCount .Greek v2_108 = 82 ∧ verseTotal .Greek v2_108 = 9681 := ⟨rfl, rfl⟩

/-- Matthew 26:3 (Pym 89, 11595). -/
def v2_109 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha]
  ]
theorem v2_109_pair : verseCount .Greek v2_109 = 89 ∧ verseTotal .Greek v2_109 = 11595 := ⟨rfl, rfl⟩

/-- Matthew 26:4 (Pym 59, 7653). -/
def v2_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Delta, .Omicron, .Lambda, .Omega],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v2_110_pair : verseCount .Greek v2_110 = 59 ∧ verseTotal .Greek v2_110 = 7653 := ⟨rfl, rfl⟩

/-- Matthew 26:5 (Pym 45, 4389). -/
def v2_111 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega]
  ]
theorem v2_111_pair : verseCount .Greek v2_111 = 45 ∧ verseTotal .Greek v2_111 = 4389 := ⟨rfl, rfl⟩

/-- Matthew 26:6 (Pym 51, 5287). -/
def v2_112 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Upsilon]
  ]
theorem v2_112_pair : verseCount .Greek v2_112 = 51 ∧ verseTotal .Greek v2_112 = 5287 := ⟨rfl, rfl⟩

/-- Matthew 26:7 (Pym 87, 11085). -/
def v2_113 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Alpha, .Beta, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Rho, .Upsilon, .Tau, .Iota, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v2_113_pair : verseCount .Greek v2_113 = 87 ∧ verseTotal .Greek v2_113 = 11085 := ⟨rfl, rfl⟩

/-- Matthew 26:8 (Pym 54, 4571). -/
def v2_114 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v2_114_pair : verseCount .Greek v2_114 = 54 ∧ verseTotal .Greek v2_114 = 4571 := ⟨rfl, rfl⟩

/-- Matthew 26:9 (Pym 46, 5256). -/
def v2_115 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_115_pair : verseCount .Greek v2_115 = 46 ∧ verseTotal .Greek v2_115 = 5256 := ⟨rfl, rfl⟩

/-- Matthew 26:10 (Pym 77, 7320). -/
def v2_116 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Eta, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v2_116_pair : verseCount .Greek v2_116 = 77 ∧ verseTotal .Greek v2_116 = 7320 := ⟨rfl, rfl⟩

/-- Matthew 26:11 (Pym 54, 9105). -/
def v2_117 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v2_117_pair : verseCount .Greek v2_117 = 54 ∧ verseTotal .Greek v2_117 = 9105 := ⟨rfl, rfl⟩

/-- Matthew 26:12 (Pym 68, 9044). -/
def v2_118 : VerseOf .Greek := [
    [.Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Tau, .Alpha, .Phi, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_118_pair : verseCount .Greek v2_118 = 68 ∧ verseTotal .Greek v2_118 = 9044 := ⟨rfl, rfl⟩

/-- Matthew 26:13 (Pym 100, 12472). -/
def v2_119 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Chi, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_119_pair : verseCount .Greek v2_119 = 100 ∧ verseTotal .Greek v2_119 = 12472 := ⟨rfl, rfl⟩

/-- Matthew 26:14 (Pym 68, 9081). -/
def v2_120 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_120_pair : verseCount .Greek v2_120 = 68 ∧ verseTotal .Greek v2_120 = 9081 := ⟨rfl, rfl⟩

/-- Matthew 26:15 (Pym 74, 9421). -/
def v2_121 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha]
  ]
theorem v2_121_pair : verseCount .Greek v2_121 = 74 ∧ verseTotal .Greek v2_121 = 9421 := ⟨rfl, rfl⟩

/-- Matthew 26:16 (Pym 39, 3657). -/
def v2_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega]
  ]
theorem v2_122_pair : verseCount .Greek v2_122 = 39 ∧ verseTotal .Greek v2_122 = 3657 := ⟨rfl, rfl⟩

/-- Matthew 26:17 (Pym 87, 12001). -/
def v2_123 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v2_123_pair : verseCount .Greek v2_123 = 87 ∧ verseTotal .Greek v2_123 = 12001 := ⟨rfl, rfl⟩

/-- Matthew 26:18 (Pym 121, 13610). -/
def v2_124 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_124_pair : verseCount .Greek v2_124 = 121 ∧ verseTotal .Greek v2_124 = 13610 := ⟨rfl, rfl⟩

/-- Matthew 26:19 (Pym 63, 6877). -/
def v2_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v2_125_pair : verseCount .Greek v2_125 = 63 ∧ verseTotal .Greek v2_125 = 6877 := ⟨rfl, rfl⟩

/-- Matthew 26:20 (Pym 44, 5420). -/
def v2_126 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v2_126_pair : verseCount .Greek v2_126 = 44 ∧ verseTotal .Greek v2_126 = 5420 := ⟨rfl, rfl⟩

/-- Matthew 26:21 (Pym 57, 7859). -/
def v2_127 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v2_127_pair : verseCount .Greek v2_127 = 57 ∧ verseTotal .Greek v2_127 = 7859 := ⟨rfl, rfl⟩

/-- Matthew 26:22 (Pym 62, 7031). -/
def v2_128 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon]
  ]
theorem v2_128_pair : verseCount .Greek v2_128 = 62 ∧ verseTotal .Greek v2_128 = 7031 := ⟨rfl, rfl⟩

/-- Matthew 26:23 (Pym 68, 8770). -/
def v2_129 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Epsilon, .Mu, .Beta, .Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Rho, .Upsilon, .Beta, .Lambda, .Iota, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v2_129_pair : verseCount .Greek v2_129 = 68 ∧ verseTotal .Greek v2_129 = 8770 := ⟨rfl, rfl⟩

/-- Matthew 26:24 (Pym 140, 19051). -/
def v2_130 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_130_pair : verseCount .Greek v2_130 = 140 ∧ verseTotal .Greek v2_130 = 19051 := ⟨rfl, rfl⟩

/-- Matthew 26:25 (Pym 71, 6906). -/
def v2_131 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal]
  ]
theorem v2_131_pair : verseCount .Greek v2_131 = 71 ∧ verseTotal .Greek v2_131 = 6906 := ⟨rfl, rfl⟩

/-- Matthew 26:26 (Pym 107, 13462). -/
def v2_132 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_132_pair : verseCount .Greek v2_132 = 107 ∧ verseTotal .Greek v2_132 = 13462 := ⟨rfl, rfl⟩

/-- Matthew 26:27 (Pym 66, 8683). -/
def v2_133 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v2_133_pair : verseCount .Greek v2_133 = 66 ∧ verseTotal .Greek v2_133 = 8683 := ⟨rfl, rfl⟩

/-- Matthew 26:28 (Pym 74, 8827). -/
def v2_134 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Kappa, .Chi, .Upsilon, .Nu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v2_134_pair : verseCount .Greek v2_134 = 74 ∧ verseTotal .Greek v2_134 = 8827 := ⟨rfl, rfl⟩

/-- Matthew 26:29 (Pym 121, 15888). -/
def v2_135 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Omega],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Iota, .Nu, .Omega],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_135_pair : verseCount .Greek v2_135 = 121 ∧ verseTotal .Greek v2_135 = 15888 := ⟨rfl, rfl⟩

/-- Matthew 26:30 (Pym 38, 4588). -/
def v2_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v2_136_pair : verseCount .Greek v2_136 = 38 ∧ verseTotal .Greek v2_136 = 4588 := ⟨rfl, rfl⟩

/-- Matthew 26:31 (Pym 137, 12962). -/
def v2_137 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v2_137_pair : verseCount .Greek v2_137 = 137 ∧ verseTotal .Greek v2_137 = 12962 := ⟨rfl, rfl⟩

/-- Matthew 26:32 (Pym 44, 3422). -/
def v2_138 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .Alpha, .Xi, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu]
  ]
theorem v2_138_pair : verseCount .Greek v2_138 = 44 ∧ verseTotal .Greek v2_138 = 3422 := ⟨rfl, rfl⟩

/-- Matthew 26:33 (Pym 85, 7736). -/
def v2_139 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v2_139_pair : verseCount .Greek v2_139 = 85 ∧ verseTotal .Greek v2_139 = 7736 := ⟨rfl, rfl⟩

/-- Matthew 26:34 (Pym 75, 10160). -/
def v2_140 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Mu, .Epsilon]
  ]
theorem v2_140_pair : verseCount .Greek v2_140 = 75 ∧ verseTotal .Greek v2_140 = 10160 := ⟨rfl, rfl⟩

/-- Matthew 26:35 (Pym 85, 7454). -/
def v2_141 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Nu],
    [.Delta, .Epsilon, .Eta],
    [.Mu, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Sigma, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu]
  ]
theorem v2_141_pair : verseCount .Greek v2_141 = 85 ∧ verseTotal .Greek v2_141 = 7454 := ⟨rfl, rfl⟩

/-- Matthew 26:36 (Pym 113, 14250). -/
def v2_142 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Theta, .Sigma, .Eta, .Mu, .Alpha, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v2_142_pair : verseCount .Greek v2_142 = 113 ∧ verseTotal .Greek v2_142 = 14250 := ⟨rfl, rfl⟩

/-- Matthew 26:37 (Pym 72, 6733). -/
def v2_143 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Upsilon, .Pi, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v2_143_pair : verseCount .Greek v2_143 = 72 ∧ verseTotal .Greek v2_143 = 6733 := ⟨rfl, rfl⟩

/-- Matthew 26:38 (Pym 77, 10026). -/
def v2_144 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Upsilon, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v2_144_pair : verseCount .Greek v2_144 = 77 ∧ verseTotal .Greek v2_144 = 10026 := ⟨rfl, rfl⟩

/-- Matthew 26:39 (Pym 135, 19457). -/
def v2_145 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Alpha, .Tau, .Omega],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Sigma, .Upsilon]
  ]
theorem v2_145_pair : verseCount .Greek v2_145 = 135 ∧ verseTotal .Greek v2_145 = 19457 := ⟨rfl, rfl⟩

/-- Matthew 26:40 (Pym 109, 15103). -/
def v2_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v2_146_pair : verseCount .Greek v2_146 = 109 ∧ verseTotal .Greek v2_146 = 15103 := ⟨rfl, rfl⟩

/-- Matthew 26:41 (Pym 83, 6472). -/
def v2_147 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v2_147_pair : verseCount .Greek v2_147 = 83 ∧ verseTotal .Greek v2_147 = 6472 := ⟨rfl, rfl⟩

/-- Matthew 26:42 (Pym 101, 12390). -/
def v2_148 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Iota, .Omega],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_148_pair : verseCount .Greek v2_148 = 101 ∧ verseTotal .Greek v2_148 = 12390 := ⟨rfl, rfl⟩

/-- Matthew 26:43 (Pym 68, 7104). -/
def v2_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v2_149_pair : verseCount .Greek v2_149 = 68 ∧ verseTotal .Greek v2_149 = 7104 := ⟨rfl, rfl⟩

/-- Matthew 26:44 (Pym 67, 8338). -/
def v2_150 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu]
  ]
theorem v2_150_pair : verseCount .Greek v2_150 = 67 ∧ verseTotal .Greek v2_150 = 8338 := ⟨rfl, rfl⟩

/-- Matthew 26:45 (Pym 133, 15339). -/
def v2_151 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Alpha, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu]
  ]
theorem v2_151_pair : verseCount .Greek v2_151 = 133 ∧ verseTotal .Greek v2_151 = 15339 := ⟨rfl, rfl⟩

/-- Matthew 26:46 (Pym 39, 2809). -/
def v2_152 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v2_152_pair : verseCount .Greek v2_152 = 39 ∧ verseTotal .Greek v2_152 = 2809 := ⟨rfl, rfl⟩

/-- Matthew 26:47 (Pym 124, 19070). -/
def v2_153 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v2_153_pair : verseCount .Greek v2_153 = 124 ∧ verseTotal .Greek v2_153 = 19070 := ⟨rfl, rfl⟩

/-- Matthew 26:48 (Pym 76, 9917). -/
def v2_154 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_154_pair : verseCount .Greek v2_154 = 76 ∧ verseTotal .Greek v2_154 = 9917 := ⟨rfl, rfl⟩

/-- Matthew 26:49 (Pym 59, 7544). -/
def v2_155 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Iota, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_155_pair : verseCount .Greek v2_155 = 59 ∧ verseTotal .Greek v2_155 = 7544 := ⟨rfl, rfl⟩

/-- Matthew 26:50 (Pym 94, 10054). -/
def v2_156 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Tau, .Alpha, .Iota, .Rho, .Epsilon],
    [.Epsilon, .Phi],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_156_pair : verseCount .Greek v2_156 = 94 ∧ verseTotal .Greek v2_156 = 10054 := ⟨rfl, rfl⟩

/-- Matthew 26:51 (Pym 113, 15214). -/
def v2_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Pi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omega, .Tau, .Iota, .Omicron, .Nu]
  ]
theorem v2_157_pair : verseCount .Greek v2_157 = 113 ∧ verseTotal .Greek v2_157 = 15214 := ⟨rfl, rfl⟩

/-- Matthew 26:52 (Pym 106, 12816). -/
def v2_158 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_158_pair : verseCount .Greek v2_158 = 106 ∧ verseTotal .Greek v2_158 = 12816 := ⟨rfl, rfl⟩

/-- Matthew 26:53 (Pym 88, 8756). -/
def v2_159 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omega],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu]
  ]
theorem v2_159_pair : verseCount .Greek v2_159 = 88 ∧ verseTotal .Greek v2_159 = 8756 := ⟨rfl, rfl⟩

/-- Matthew 26:54 (Pym 43, 6765). -/
def v2_160 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_160_pair : verseCount .Greek v2_160 = 43 ∧ verseTotal .Greek v2_160 = 6765 := ⟨rfl, rfl⟩

/-- Matthew 26:55 (Pym 138, 15345). -/
def v2_161 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Upsilon, .Lambda, .Omega, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Omicron, .Mu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v2_161_pair : verseCount .Greek v2_161 = 138 ∧ verseTotal .Greek v2_161 = 15345 := ⟨rfl, rfl⟩

/-- Matthew 26:56 (Pym 87, 12057). -/
def v2_162 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu]
  ]
theorem v2_162_pair : verseCount .Greek v2_162 = 87 ∧ verseTotal .Greek v2_162 = 12057 := ⟨rfl, rfl⟩

/-- Matthew 26:57 (Pym 96, 9232). -/
def v2_163 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v2_163_pair : verseCount .Greek v2_163 = 96 ∧ verseTotal .Greek v2_163 = 9232 := ⟨rfl, rfl⟩

/-- Matthew 26:58 (Pym 104, 14997). -/
def v2_164 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_164_pair : verseCount .Greek v2_164 = 104 ∧ verseTotal .Greek v2_164 = 14997 := ⟨rfl, rfl⟩

/-- Matthew 26:59 (Pym 84, 11823). -/
def v2_165 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v2_165_pair : verseCount .Greek v2_165 = 84 ∧ verseTotal .Greek v2_165 = 11823 := ⟨rfl, rfl⟩

/-- Matthew 26:60 (Pym 66, 10247). -/
def v2_166 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v2_166_pair : verseCount .Greek v2_166 = 66 ∧ verseTotal .Greek v2_166 = 10247 := ⟨rfl, rfl⟩

/-- Matthew 26:61 (Pym 71, 7825). -/
def v2_167 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v2_167_pair : verseCount .Greek v2_167 = 71 ∧ verseTotal .Greek v2_167 = 7825 := ⟨rfl, rfl⟩

/-- Matthew 26:62 (Pym 67, 8617). -/
def v2_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v2_168_pair : verseCount .Greek v2_168 = 67 ∧ verseTotal .Greek v2_168 = 8617 := ⟨rfl, rfl⟩

/-- Matthew 26:63 (Pym 105, 14942). -/
def v2_169 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Iota, .Omega, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Omicron, .Rho, .Kappa, .Iota, .Zeta, .Omega],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v2_169_pair : verseCount .Greek v2_169 = 105 ∧ verseTotal .Greek v2_169 = 14942 := ⟨rfl, rfl⟩

/-- Matthew 26:64 (Pym 128, 18407). -/
def v2_170 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v2_170_pair : verseCount .Greek v2_170 = 128 ∧ verseTotal .Greek v2_170 = 18407 := ⟨rfl, rfl⟩

/-- Matthew 26:65 (Pym 105, 12954). -/
def v2_171 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Rho, .Rho, .Eta, .Xi, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Iota, .Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v2_171_pair : verseCount .Greek v2_171 = 105 ∧ verseTotal .Greek v2_171 = 12954 := ⟨rfl, rfl⟩

/-- Matthew 26:66 (Pym 50, 4395). -/
def v2_172 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_172_pair : verseCount .Greek v2_172 = 50 ∧ verseTotal .Greek v2_172 = 4395 := ⟨rfl, rfl⟩

/-- Matthew 26:67 (Pym 61, 7247). -/
def v2_173 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Tau, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Omicron, .Lambda, .Alpha, .Phi, .Iota, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Alpha, .Pi, .Iota, .Sigma, .Alpha, .Nu]
  ]
theorem v2_173_pair : verseCount .Greek v2_173 = 61 ∧ verseTotal .Greek v2_173 = 7247 := ⟨rfl, rfl⟩

/-- Matthew 26:68 (Pym 46, 5611). -/
def v2_174 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v2_174_pair : verseCount .Greek v2_174 = 46 ∧ verseTotal .Greek v2_174 = 5611 := ⟨rfl, rfl⟩

/-- Matthew 26:69 (Pym 91, 9299). -/
def v2_175 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Iota, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Eta, .Sigma, .Theta, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_175_pair : verseCount .Greek v2_175 = 91 ∧ verseTotal .Greek v2_175 = 9299 := ⟨rfl, rfl⟩

/-- Matthew 26:70 (Pym 46, 4682). -/
def v2_176 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_176_pair : verseCount .Greek v2_176 = 46 ∧ verseTotal .Greek v2_176 = 4682 := ⟨rfl, rfl⟩

/-- Matthew 26:71 (Pym 81, 8544). -/
def v2_177 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_177_pair : verseCount .Greek v2_177 = 81 ∧ verseTotal .Greek v2_177 = 8544 := ⟨rfl, rfl⟩

/-- Matthew 26:72 (Pym 46, 4480). -/
def v2_178 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Omicron, .Rho, .Kappa, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v2_178_pair : verseCount .Greek v2_178 = 46 ∧ verseTotal .Greek v2_178 = 4480 := ⟨rfl, rfl⟩

/-- Matthew 26:73 (Pym 92, 10991). -/
def v2_179 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Lambda, .Alpha, .Lambda, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v2_179_pair : verseCount .Greek v2_179 = 92 ∧ verseTotal .Greek v2_179 = 10991 := ⟨rfl, rfl⟩

/-- Matthew 26:74 (Pym 79, 9488). -/
def v2_180 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Mu, .Nu, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_180_pair : verseCount .Greek v2_180 = 79 ∧ verseTotal .Greek v2_180 = 9488 := ⟨rfl, rfl⟩

/-- Matthew 26:75 (Pym 104, 11731). -/
def v2_181 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Iota, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Rho, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Iota, .Kappa, .Rho, .Omega, .SigmaFinal]
  ]
theorem v2_181_pair : verseCount .Greek v2_181 = 104 ∧ verseTotal .Greek v2_181 = 11731 := ⟨rfl, rfl⟩

/-- Matthew 27:1 (Pym 103, 12740). -/
def v2_182 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_182_pair : verseCount .Greek v2_182 = 103 ∧ verseTotal .Greek v2_182 = 12740 := ⟨rfl, rfl⟩

/-- Matthew 27:2 (Pym 51, 5435). -/
def v2_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega],
    [.Tau, .Omega],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Iota]
  ]
theorem v2_183_pair : verseCount .Greek v2_183 = 51 ∧ verseTotal .Greek v2_183 = 5435 := ⟨rfl, rfl⟩

/-- Matthew 27:3 (Pym 110, 12188). -/
def v2_184 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Iota, .Delta, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_184_pair : verseCount .Greek v2_184 = 110 ∧ verseTotal .Greek v2_184 = 12188 := ⟨rfl, rfl⟩

/-- Matthew 27:4 (Pym 53, 5917). -/
def v2_185 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Alpha, .Theta, .Omega, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Omicron, .Psi, .Eta]
  ]
theorem v2_185_pair : verseCount .Greek v2_185 = 53 ∧ verseTotal .Greek v2_185 = 5917 := ⟨rfl, rfl⟩

/-- Matthew 27:5 (Pym 55, 6112). -/
def v2_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Iota, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Xi, .Alpha, .Tau, .Omicron]
  ]
theorem v2_186_pair : verseCount .Greek v2_186 = 55 ∧ verseTotal .Greek v2_186 = 6112 := ⟨rfl, rfl⟩

/-- Matthew 27:6 (Pym 89, 7334). -/
def v2_187 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Rho, .Beta, .Alpha, .Nu, .Alpha, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Iota, .Mu, .Eta],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_187_pair : verseCount .Greek v2_187 = 89 ∧ verseTotal .Greek v2_187 = 7334 := ⟨rfl, rfl⟩

/-- Matthew 27:7 (Pym 72, 8622). -/
def v2_188 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Phi, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_188_pair : verseCount .Greek v2_188 = 72 ∧ verseTotal .Greek v2_188 = 8622 := ⟨rfl, rfl⟩

/-- Matthew 27:8 (Pym 47, 3950). -/
def v2_189 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Gamma, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v2_189_pair : verseCount .Greek v2_189 = 47 ∧ verseTotal .Greek v2_189 = 3950 := ⟨rfl, rfl⟩

/-- Matthew 27:9 (Pym 123, 13523). -/
def v2_190 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Mu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v2_190_pair : verseCount .Greek v2_190 = 123 ∧ verseTotal .Greek v2_190 = 13523 := ⟨rfl, rfl⟩

/-- Matthew 27:10 (Pym 57, 6435). -/
def v2_191 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_191_pair : verseCount .Greek v2_191 = 57 ∧ verseTotal .Greek v2_191 = 6435 := ⟨rfl, rfl⟩

/-- Matthew 27:11 (Pym 109, 13898). -/
def v2_192 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_192_pair : verseCount .Greek v2_192 = 109 ∧ verseTotal .Greek v2_192 = 13898 := ⟨rfl, rfl⟩

/-- Matthew 27:12 (Pym 69, 9354). -/
def v2_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron]
  ]
theorem v2_193_pair : verseCount .Greek v2_193 = 69 ∧ verseTotal .Greek v2_193 = 9354 := ⟨rfl, rfl⟩

/-- Matthew 27:13 (Pym 53, 7200). -/
def v2_194 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v2_194_pair : verseCount .Greek v2_194 = 53 ∧ verseTotal .Greek v2_194 = 7200 := ⟨rfl, rfl⟩

/-- Matthew 27:14 (Pym 59, 5904). -/
def v2_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Alpha],
    [.Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v2_195_pair : verseCount .Greek v2_195 = 59 ∧ verseTotal .Greek v2_195 = 5904 := ⟨rfl, rfl⟩

/-- Matthew 27:15 (Pym 57, 6652). -/
def v2_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Omega, .Theta, .Epsilon, .Iota],
    [.Omicron],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v2_196_pair : verseCount .Greek v2_196 = 57 ∧ verseTotal .Greek v2_196 = 6652 := ⟨rfl, rfl⟩

/-- Matthew 27:16 (Pym 49, 3481). -/
def v2_197 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Eta, .Mu, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu]
  ]
theorem v2_197_pair : verseCount .Greek v2_197 = 49 ∧ verseTotal .Greek v2_197 = 3481 := ⟨rfl, rfl⟩

/-- Matthew 27:17 (Pym 101, 12501). -/
def v2_198 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v2_198_pair : verseCount .Greek v2_198 = 101 ∧ verseTotal .Greek v2_198 = 12501 := ⟨rfl, rfl⟩

/-- Matthew 27:18 (Pym 33, 3157). -/
def v2_199 : VerseOf .Greek := [
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_199_pair : verseCount .Greek v2_199 = 33 ∧ verseTotal .Greek v2_199 = 3157 := ⟨rfl, rfl⟩

/-- Matthew 27:19 (Pym 125, 13208). -/
def v2_200 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Alpha, .Theta, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Alpha, .Rho],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_200_pair : verseCount .Greek v2_200 = 125 ∧ verseTotal .Greek v2_200 = 13208 := ⟨rfl, rfl⟩

/-- Matthew 27:20 (Pym 91, 10127). -/
def v2_201 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v2_201_pair : verseCount .Greek v2_201 = 91 ∧ verseTotal .Greek v2_201 = 10127 := ⟨rfl, rfl⟩

/-- Matthew 27:21 (Pym 80, 8006). -/
def v2_202 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu]
  ]
theorem v2_202_pair : verseCount .Greek v2_202 = 80 ∧ verseTotal .Greek v2_202 = 8006 := ⟨rfl, rfl⟩

/-- Matthew 27:22 (Pym 79, 10926). -/
def v2_203 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta, .Tau, .Omega]
  ]
theorem v2_203_pair : verseCount .Greek v2_203 = 79 ∧ verseTotal .Greek v2_203 = 10926 := ⟨rfl, rfl⟩

/-- Matthew 27:23 (Pym 61, 7113). -/
def v2_204 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta, .Tau, .Omega]
  ]
theorem v2_204_pair : verseCount .Greek v2_204 = 61 ∧ verseTotal .Greek v2_204 = 7113 := ⟨rfl, rfl⟩

/-- Matthew 27:24 (Pym 139, 19424). -/
def v2_205 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Alpha, .Pi, .Epsilon, .Nu, .Iota, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Theta, .Omega, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v2_205_pair : verseCount .Greek v2_205 = 139 ∧ verseTotal .Greek v2_205 = 19424 := ⟨rfl, rfl⟩

/-- Matthew 27:25 (Pym 60, 5386). -/
def v2_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v2_206_pair : verseCount .Greek v2_206 = 60 ∧ verseTotal .Greek v2_206 = 5386 := ⟨rfl, rfl⟩

/-- Matthew 27:26 (Pym 71, 8987). -/
def v2_207 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Phi, .Rho, .Alpha, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v2_207_pair : verseCount .Greek v2_207 = 71 ∧ verseTotal .Greek v2_207 = 8987 := ⟨rfl, rfl⟩

/-- Matthew 27:27 (Pym 93, 10750). -/
def v2_208 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu]
  ]
theorem v2_208_pair : verseCount .Greek v2_208 = 93 ∧ verseTotal .Greek v2_208 = 10750 := ⟨rfl, rfl⟩

/-- Matthew 27:28 (Pym 47, 5150). -/
def v2_209 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Delta, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Chi, .Lambda, .Alpha, .Mu, .Upsilon, .Delta, .Alpha],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Iota, .Nu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_209_pair : verseCount .Greek v2_209 = 47 ∧ verseTotal .Greek v2_209 = 5150 := ⟨rfl, rfl⟩

/-- Matthew 27:29 (Pym 154, 17225). -/
def v2_210 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Nu, .Upsilon, .Pi, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v2_210_pair : verseCount .Greek v2_210 = 154 ∧ verseTotal .Greek v2_210 = 17225 := ⟨rfl, rfl⟩

/-- Matthew 27:30 (Pym 66, 7032). -/
def v2_211 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Tau, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_211_pair : verseCount .Greek v2_211 = 66 ∧ verseTotal .Greek v2_211 = 7032 := ⟨rfl, rfl⟩

/-- Matthew 27:31 (Pym 101, 12215). -/
def v2_212 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Alpha, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Lambda, .Alpha, .Mu, .Upsilon, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Iota]
  ]
theorem v2_212_pair : verseCount .Greek v2_212 = 101 ∧ verseTotal .Greek v2_212 = 12215 := ⟨rfl, rfl⟩

/-- Matthew 27:32 (Pym 85, 10003). -/
def v2_213 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Gamma, .Alpha, .Rho, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_213_pair : verseCount .Greek v2_213 = 85 ∧ verseTotal .Greek v2_213 = 10003 := ⟨rfl, rfl⟩

/-- Matthew 27:33 (Pym 62, 4473). -/
def v2_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Gamma, .Omicron, .Lambda, .Gamma, .Omicron, .Theta, .Alpha],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_214_pair : verseCount .Greek v2_214 = 62 ∧ verseTotal .Greek v2_214 = 4473 := ⟨rfl, rfl⟩

/-- Matthew 27:34 (Pym 68, 6318). -/
def v2_215 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v2_215_pair : verseCount .Greek v2_215 = 68 ∧ verseTotal .Greek v2_215 = 6318 := ⟨rfl, rfl⟩

/-- Matthew 27:35 (Pym 59, 6982). -/
def v2_216 : VerseOf .Greek := [
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu]
  ]
theorem v2_216_pair : verseCount .Greek v2_216 = 59 ∧ verseTotal .Greek v2_216 = 6982 := ⟨rfl, rfl⟩

/-- Matthew 27:36 (Pym 28, 2038). -/
def v2_217 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v2_217_pair : verseCount .Greek v2_217 = 28 ∧ verseTotal .Greek v2_217 = 2038 := ⟨rfl, rfl⟩

/-- Matthew 27:37 (Pym 92, 11700). -/
def v2_218 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v2_218_pair : verseCount .Greek v2_218 = 92 ∧ verseTotal .Greek v2_218 = 11700 := ⟨rfl, rfl⟩

/-- Matthew 27:38 (Pym 58, 9706). -/
def v2_219 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Upsilon, .Omicron],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_219_pair : verseCount .Greek v2_219 = 58 ∧ verseTotal .Greek v2_219 = 9706 := ⟨rfl, rfl⟩

/-- Matthew 27:39 (Pym 59, 7212). -/
def v2_220 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_220_pair : verseCount .Greek v2_220 = 59 ∧ verseTotal .Greek v2_220 = 7212 := ⟨rfl, rfl⟩

/-- Matthew 27:40 (Pym 102, 12264). -/
def v2_221 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omega, .Nu],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Theta, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v2_221_pair : verseCount .Greek v2_221 = 102 ∧ verseTotal .Greek v2_221 = 12264 := ⟨rfl, rfl⟩

/-- Matthew 27:41 (Pym 68, 8172). -/
def v2_222 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu]
  ]
theorem v2_222_pair : verseCount .Greek v2_222 = 68 ∧ verseTotal .Greek v2_222 = 8172 := ⟨rfl, rfl⟩

/-- Matthew 27:42 (Pym 96, 13640). -/
def v2_223 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_223_pair : verseCount .Greek v2_223 = 96 ∧ verseTotal .Greek v2_223 = 13640 := ⟨rfl, rfl⟩

/-- Matthew 27:43 (Pym 63, 5926). -/
def v2_224 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Rho, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_224_pair : verseCount .Greek v2_224 = 63 ∧ verseTotal .Greek v2_224 = 5926 := ⟨rfl, rfl⟩

/-- Matthew 27:44 (Pym 55, 8833). -/
def v2_225 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omega, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_225_pair : verseCount .Greek v2_225 = 55 ∧ verseTotal .Greek v2_225 = 8833 := ⟨rfl, rfl⟩

/-- Matthew 27:45 (Pym 54, 6608). -/
def v2_226 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_226_pair : verseCount .Greek v2_226 = 54 ∧ verseTotal .Greek v2_226 = 6608 := ⟨rfl, rfl⟩

/-- Matthew 27:46 (Pym 108, 10423). -/
def v2_227 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Alpha, .Nu, .Epsilon, .Beta, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Eta, .Lambda, .Iota],
    [.Eta, .Lambda, .Iota],
    [.Lambda, .Epsilon, .Mu, .Alpha],
    [.Sigma, .Alpha, .Beta, .Alpha, .Chi, .Theta, .Alpha, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .SigmaFinal]
  ]
theorem v2_227_pair : verseCount .Greek v2_227 = 108 ∧ verseTotal .Greek v2_227 = 10423 := ⟨rfl, rfl⟩

/-- Matthew 27:47 (Pym 57, 7811). -/
def v2_228 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_228_pair : verseCount .Greek v2_228 = 57 ∧ verseTotal .Greek v2_228 = 7811 := ⟨rfl, rfl⟩

/-- Matthew 27:48 (Pym 83, 9980). -/
def v2_229 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Gamma, .Gamma, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Omicron, .Xi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omega],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Zeta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_229_pair : verseCount .Greek v2_229 = 83 ∧ verseTotal .Greek v2_229 = 9980 := ⟨rfl, rfl⟩

/-- Matthew 27:49 (Pym 50, 6293). -/
def v2_230 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_230_pair : verseCount .Greek v2_230 = 50 ∧ verseTotal .Greek v2_230 = 6293 := ⟨rfl, rfl⟩

/-- Matthew 27:50 (Pym 44, 4495). -/
def v2_231 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v2_231_pair : verseCount .Greek v2_231 = 44 ∧ verseTotal .Greek v2_231 = 4495 := ⟨rfl, rfl⟩

/-- Matthew 27:51 (Pym 89, 10276). -/
def v2_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Epsilon, .Sigma, .Epsilon, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v2_232_pair : verseCount .Greek v2_232 = 89 ∧ verseTotal .Greek v2_232 = 10276 := ⟨rfl, rfl⟩

/-- Matthew 27:52 (Pym 65, 7310). -/
def v2_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v2_233_pair : verseCount .Greek v2_233 = 65 ∧ verseTotal .Greek v2_233 = 7310 := ⟨rfl, rfl⟩

/-- Matthew 27:53 (Pym 92, 8061). -/
def v2_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_234_pair : verseCount .Greek v2_234 = 92 ∧ verseTotal .Greek v2_234 = 8061 := ⟨rfl, rfl⟩

/-- Matthew 27:54 (Pym 121, 13905). -/
def v2_235 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_235_pair : verseCount .Greek v2_235 = 121 ∧ verseTotal .Greek v2_235 = 13905 := ⟨rfl, rfl⟩

/-- Matthew 27:55 (Pym 99, 9771). -/
def v2_236 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_236_pair : verseCount .Greek v2_236 = 99 ∧ verseTotal .Greek v2_236 = 9771 := ⟨rfl, rfl⟩

/-- Matthew 27:56 (Pym 79, 8307). -/
def v2_237 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_237_pair : verseCount .Greek v2_237 = 79 ∧ verseTotal .Greek v2_237 = 8307 := ⟨rfl, rfl⟩

/-- Matthew 27:57 (Pym 89, 10711). -/
def v2_238 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Rho, .Iota, .Mu, .Alpha, .Theta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Nu, .Omicron, .Mu, .Alpha],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Eta, .Tau, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v2_238_pair : verseCount .Greek v2_238 = 89 ∧ verseTotal .Greek v2_238 = 10711 := ⟨rfl, rfl⟩

/-- Matthew 27:58 (Pym 74, 10920). -/
def v2_239 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_239_pair : verseCount .Greek v2_239 = 74 ∧ verseTotal .Greek v2_239 = 10920 := ⟨rfl, rfl⟩

/-- Matthew 27:59 (Pym 47, 6125). -/
def v2_240 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Upsilon, .Lambda, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Sigma, .Iota, .Nu, .Delta, .Omicron, .Nu, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha]
  ]
theorem v2_240_pair : verseCount .Greek v2_240 = 47 ∧ verseTotal .Greek v2_240 = 6125 := ⟨rfl, rfl⟩

/-- Matthew 27:60 (Pym 102, 10691). -/
def v2_241 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega],
    [.Omicron],
    [.Epsilon, .Lambda, .Alpha, .Tau, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v2_241_pair : verseCount .Greek v2_241 = 102 ∧ verseTotal .Greek v2_241 = 10691 := ⟨rfl, rfl⟩

/-- Matthew 27:61 (Pym 62, 3394). -/
def v2_242 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Phi, .Omicron, .Upsilon]
  ]
theorem v2_242_pair : verseCount .Greek v2_242 = 62 ∧ verseTotal .Greek v2_242 = 3394 := ⟨rfl, rfl⟩

/-- Matthew 27:62 (Pym 84, 8326). -/
def v2_243 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v2_243_pair : verseCount .Greek v2_243 = 84 ∧ verseTotal .Greek v2_243 = 8326 := ⟨rfl, rfl⟩

/-- Matthew 27:63 (Pym 75, 5735). -/
def v2_244 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Lambda, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Zeta, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v2_244_pair : verseCount .Greek v2_244 = 75 ∧ verseTotal .Greek v2_244 = 5735 := ⟨rfl, rfl⟩

/-- Matthew 27:64 (Pym 158, 22849). -/
def v2_245 : VerseOf .Greek := [
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Phi, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_245_pair : verseCount .Greek v2_245 = 158 ∧ verseTotal .Greek v2_245 = 22849 := ⟨rfl, rfl⟩

/-- Matthew 27:65 (Pym 58, 8366). -/
def v2_246 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Omicron, .Upsilon, .Sigma, .Tau, .Omega, .Delta, .Iota, .Alpha, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v2_246_pair : verseCount .Greek v2_246 = 58 ∧ verseTotal .Greek v2_246 = 8366 := ⟨rfl, rfl⟩

/-- Matthew 27:66 (Pym 71, 9042). -/
def v2_247 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Phi, .Omicron, .Nu],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Upsilon, .Sigma, .Tau, .Omega, .Delta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_247_pair : verseCount .Greek v2_247 = 71 ∧ verseTotal .Greek v2_247 = 9042 := ⟨rfl, rfl⟩

/-- Matthew 28:1 (Pym 91, 9594). -/
def v2_248 : VerseOf .Greek := [
    [.Omicron, .Psi, .Epsilon],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Phi, .Omega, .Sigma, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Phi, .Omicron, .Nu]
  ]
theorem v2_248_pair : verseCount .Greek v2_248 = 91 ∧ verseTotal .Greek v2_248 = 9594 := ⟨rfl, rfl⟩

/-- Matthew 28:2 (Pym 107, 10290). -/
def v2_249 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Upsilon, .Lambda, .Iota, .Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_249_pair : verseCount .Greek v2_249 = 107 ∧ verseTotal .Greek v2_249 = 10290 := ⟨rfl, rfl⟩

/-- Matthew 28:3 (Pym 52, 8068). -/
def v2_250 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Chi, .Iota, .Omega, .Nu]
  ]
theorem v2_250_pair : verseCount .Greek v2_250 = 52 ∧ verseTotal .Greek v2_250 = 8068 := ⟨rfl, rfl⟩

/-- Matthew 28:4 (Pym 60, 6969). -/
def v2_251 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota]
  ]
theorem v2_251_pair : verseCount .Greek v2_251 = 60 ∧ verseTotal .Greek v2_251 = 6969 := ⟨rfl, rfl⟩

/-- Matthew 28:5 (Pym 90, 8028). -/
def v2_252 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v2_252_pair : verseCount .Greek v2_252 = 90 ∧ verseTotal .Greek v2_252 = 8028 := ⟨rfl, rfl⟩

/-- Matthew 28:6 (Pym 58, 6339). -/
def v2_253 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron]
  ]
theorem v2_253_pair : verseCount .Greek v2_253 = 58 ∧ verseTotal .Greek v2_253 = 6339 := ⟨rfl, rfl⟩

/-- Matthew 28:7 (Pym 123, 12965). -/
def v2_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v2_254_pair : verseCount .Greek v2_254 = 123 ∧ verseTotal .Greek v2_254 = 12965 := ⟨rfl, rfl⟩

/-- Matthew 28:8 (Pym 89, 9024). -/
def v2_255 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_255_pair : verseCount .Greek v2_255 = 89 ∧ verseTotal .Greek v2_255 = 9024 := ⟨rfl, rfl⟩

/-- Matthew 28:9 (Pym 98, 12417). -/
def v2_256 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_256_pair : verseCount .Greek v2_256 = 98 ∧ verseTotal .Greek v2_256 = 12417 := ⟨rfl, rfl⟩

/-- Matthew 28:10 (Pym 106, 9847). -/
def v2_257 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_257_pair : verseCount .Greek v2_257 = 106 ∧ verseTotal .Greek v2_257 = 9847 := ⟨rfl, rfl⟩

/-- Matthew 28:11 (Pym 100, 11484). -/
def v2_258 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Upsilon, .Sigma, .Tau, .Omega, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v2_258_pair : verseCount .Greek v2_258 = 100 ∧ verseTotal .Greek v2_258 = 11484 := ⟨rfl, rfl⟩

/-- Matthew 28:12 (Pym 85, 12003). -/
def v2_259 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v2_259_pair : verseCount .Greek v2_259 = 85 ∧ verseTotal .Greek v2_259 = 12003 := ⟨rfl, rfl⟩

/-- Matthew 28:13 (Pym 71, 9188). -/
def v2_260 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Psi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Omicron, .Iota, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v2_260_pair : verseCount .Greek v2_260 = 71 ∧ verseTotal .Greek v2_260 = 9188 := ⟨rfl, rfl⟩

/-- Matthew 28:14 (Pym 76, 6911). -/
def v2_261 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v2_261_pair : verseCount .Greek v2_261 = 76 ∧ verseTotal .Greek v2_261 = 6911 := ⟨rfl, rfl⟩

/-- Matthew 28:15 (Pym 100, 9334). -/
def v2_262 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Phi, .Eta, .Mu, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v2_262_pair : verseCount .Greek v2_262 = 100 ∧ verseTotal .Greek v2_262 = 9334 := ⟨rfl, rfl⟩

/-- Matthew 28:16 (Pym 74, 6351). -/
def v2_263 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Tau, .Alpha, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_263_pair : verseCount .Greek v2_263 = 74 ∧ verseTotal .Greek v2_263 = 6351 := ⟨rfl, rfl⟩

/-- Matthew 28:17 (Pym 40, 3535). -/
def v2_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Delta, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Nu]
  ]
theorem v2_264_pair : verseCount .Greek v2_264 = 40 ∧ verseTotal .Greek v2_264 = 3535 := ⟨rfl, rfl⟩

/-- Matthew 28:18 (Pym 77, 8096). -/
def v2_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v2_265_pair : verseCount .Greek v2_265 = 77 ∧ verseTotal .Greek v2_265 = 8096 := ⟨rfl, rfl⟩

/-- Matthew 28:19 (Pym 102, 12663). -/
def v2_266 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_266_pair : verseCount .Greek v2_266 = 102 ∧ verseTotal .Greek v2_266 = 12663 := ⟨rfl, rfl⟩

/-- Matthew 28:20 (Pym 106, 13099). -/
def v2_267 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_267_pair : verseCount .Greek v2_267 = 106 ∧ verseTotal .Greek v2_267 = 13099 := ⟨rfl, rfl⟩
