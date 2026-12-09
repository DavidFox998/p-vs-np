/-!
# The Tapestry — NT 27-Re, part 2 of 2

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


/-- Revelation 22:17 (Pym 96, 16535). -/
def v1_0 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Nu, .Upsilon, .Mu, .Phi, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Psi, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omega],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 96 ∧ verseTotal .Greek v1_0 = 16535 := ⟨rfl, rfl⟩

/-- Revelation 22:18 (Pym 139, 20073). -/
def v1_1 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 139 ∧ verseTotal .Greek v1_1 = 20073 := ⟨rfl, rfl⟩

/-- Revelation 22:19 (Pym 146, 22543). -/
def v1_2 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Lambda, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 146 ∧ verseTotal .Greek v1_2 = 22543 := ⟨rfl, rfl⟩

/-- Revelation 22:20 (Pym 52, 7601). -/
def v1_3 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Nu, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 52 ∧ verseTotal .Greek v1_3 = 7601 := ⟨rfl, rfl⟩

/-- Revelation 22:21 (Pym 30, 5004). -/
def v1_4 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 30 ∧ verseTotal .Greek v1_4 = 5004 := ⟨rfl, rfl⟩
