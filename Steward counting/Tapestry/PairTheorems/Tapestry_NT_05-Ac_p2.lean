/-!
# The Tapestry — NT 05-Ac, part 2 of 3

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


/-- Acts 11:18 (Pym 98, 9602). -/
def v1_0 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Sigma, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 98 ∧ verseTotal .Greek v1_0 = 9602 := ⟨rfl, rfl⟩

/-- Acts 11:19 (Pym 136, 14351). -/
def v1_1 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omega],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Pi, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 136 ∧ verseTotal .Greek v1_1 = 14351 := ⟨rfl, rfl⟩

/-- Acts 11:20 (Pym 129, 12213). -/
def v1_2 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Pi, .Rho, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 129 ∧ verseTotal .Greek v1_2 = 12213 := ⟨rfl, rfl⟩

/-- Acts 11:21 (Pym 69, 9296). -/
def v1_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 69 ∧ verseTotal .Greek v1_3 = 9296 := ⟨rfl, rfl⟩

/-- Acts 11:22 (Pym 100, 11074). -/
def v1_4 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 100 ∧ verseTotal .Greek v1_4 = 11074 := ⟨rfl, rfl⟩

/-- Acts 11:23 (Pym 100, 10871). -/
def v1_5 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 100 ∧ verseTotal .Greek v1_5 = 10871 := ⟨rfl, rfl⟩

/-- Acts 11:24 (Pym 78, 9153). -/
def v1_6 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Epsilon, .Theta, .Eta],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 78 ∧ verseTotal .Greek v1_6 = 9153 := ⟨rfl, rfl⟩

/-- Acts 11:25 (Pym 34, 2449). -/
def v1_7 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Rho, .Sigma, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 34 ∧ verseTotal .Greek v1_7 = 2449 := ⟨rfl, rfl⟩

/-- Acts 11:26 (Pym 151, 16888). -/
def v1_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 151 ∧ verseTotal .Greek v1_8 = 16888 := ⟨rfl, rfl⟩

/-- Acts 11:27 (Pym 65, 6946). -/
def v1_9 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 65 ∧ verseTotal .Greek v1_9 = 6946 := ⟨rfl, rfl⟩

/-- Acts 11:28 (Pym 122, 10368). -/
def v1_10 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Beta, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Eta, .Mu, .Alpha, .Nu, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Iota, .Mu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Delta, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 122 ∧ verseTotal .Greek v1_10 = 10368 := ⟨rfl, rfl⟩

/-- Acts 11:29 (Pym 99, 13132). -/
def v1_11 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Pi, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Omega, .Rho, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 99 ∧ verseTotal .Greek v1_11 = 13132 := ⟨rfl, rfl⟩

/-- Acts 11:30 (Pym 70, 7348). -/
def v1_12 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 70 ∧ verseTotal .Greek v1_12 = 7348 := ⟨rfl, rfl⟩

/-- Acts 12:1 (Pym 83, 8760). -/
def v1_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 83 ∧ verseTotal .Greek v1_13 = 8760 := ⟨rfl, rfl⟩

/-- Acts 12:2 (Pym 40, 4334). -/
def v1_14 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Eta]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 40 ∧ verseTotal .Greek v1_14 = 4334 := ⟨rfl, rfl⟩

/-- Acts 12:3 (Pym 82, 8982). -/
def v1_15 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 82 ∧ verseTotal .Greek v1_15 = 8982 := ⟨rfl, rfl⟩

/-- Acts 12:4 (Pym 117, 15667). -/
def v1_16 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Omega, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 117 ∧ verseTotal .Greek v1_16 = 15667 := ⟨rfl, rfl⟩

/-- Acts 12:5 (Pym 93, 10628). -/
def v1_17 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Iota, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 93 ∧ verseTotal .Greek v1_17 = 10628 := ⟨rfl, rfl⟩

/-- Acts 12:6 (Pym 144, 17573). -/
def v1_18 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Eta, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 144 ∧ verseTotal .Greek v1_18 = 17573 := ⟨rfl, rfl⟩

/-- Acts 12:7 (Pym 145, 18421). -/
def v1_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Mu, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 145 ∧ verseTotal .Greek v1_19 = 18421 := ⟨rfl, rfl⟩

/-- Acts 12:8 (Pym 116, 11679). -/
def v1_20 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Omega, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 116 ∧ verseTotal .Greek v1_20 = 11679 := ⟨rfl, rfl⟩

/-- Acts 12:9 (Pym 87, 5890). -/
def v1_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 87 ∧ verseTotal .Greek v1_21 = 5890 := ⟨rfl, rfl⟩

/-- Acts 12:10 (Pym 168, 16609). -/
def v1_22 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Iota, .Delta, .Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Eta],
    [.Eta, .Nu, .Omicron, .Iota, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Rho, .Upsilon, .Mu, .Eta, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Eta],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 168 ∧ verseTotal .Greek v1_22 = 16609 := ⟨rfl, rfl⟩

/-- Acts 12:11 (Pym 147, 16945). -/
def v1_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Mu, .Epsilon],
    [.Epsilon, .Kappa],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 147 ∧ verseTotal .Greek v1_23 = 16945 := ⟨rfl, rfl⟩

/-- Acts 12:12 (Pym 115, 12427). -/
def v1_24 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Iota, .Delta, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Theta, .Rho, .Omicron, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 115 ∧ verseTotal .Greek v1_24 = 12427 := ⟨rfl, rfl⟩

/-- Acts 12:13 (Pym 71, 8649). -/
def v1_25 : VerseOf .Greek := [
    [.Kappa, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Rho, .Omicron, .Delta, .Eta]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 71 ∧ verseTotal .Greek v1_25 = 8649 := ⟨rfl, rfl⟩

/-- Acts 12:14 (Pym 111, 13903). -/
def v1_26 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 111 ∧ verseTotal .Greek v1_26 = 13903 := ⟨rfl, rfl⟩

/-- Acts 12:15 (Pym 76, 8096). -/
def v1_27 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Mu, .Alpha, .Iota, .Nu, .Eta],
    [.Eta],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Iota, .Sigma, .Chi, .Upsilon, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 76 ∧ verseTotal .Greek v1_27 = 8096 := ⟨rfl, rfl⟩

/-- Acts 12:16 (Pym 57, 5021). -/
def v1_28 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Nu, .Epsilon, .Nu],
    [.Kappa, .Rho, .Omicron, .Upsilon, .Omega, .Nu],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 57 ∧ verseTotal .Greek v1_28 = 5021 := ⟨rfl, rfl⟩

/-- Acts 12:17 (Pym 156, 17350). -/
def v1_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Epsilon, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Sigma, .Iota, .Gamma, .Alpha, .Nu],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 156 ∧ verseTotal .Greek v1_29 = 17350 := ⟨rfl, rfl⟩

/-- Acts 12:18 (Pym 71, 7529). -/
def v1_30 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Alpha, .Rho, .Alpha, .Chi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 71 ∧ verseTotal .Greek v1_30 = 7529 := ⟨rfl, rfl⟩

/-- Acts 12:19 (Pym 118, 11938). -/
def v1_31 : VerseOf .Greek := [
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Beta, .Epsilon, .Nu]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 118 ∧ verseTotal .Greek v1_31 = 11938 := ⟨rfl, rfl⟩

/-- Acts 12:20 (Pym 163, 20928). -/
def v1_32 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Theta, .Upsilon, .Mu, .Omicron, .Mu, .Alpha, .Chi, .Omega, .Nu],
    [.Tau, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Iota, .Tau, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Kappa, .Eta, .SigmaFinal]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 163 ∧ verseTotal .Greek v1_32 = 20928 := ⟨rfl, rfl⟩

/-- Acts 12:21 (Pym 88, 7893). -/
def v1_33 : VerseOf .Greek := [
    [.Tau, .Alpha, .Kappa, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Eta, .Mu, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 88 ∧ verseTotal .Greek v1_33 = 7893 := ⟨rfl, rfl⟩

/-- Acts 12:22 (Pym 38, 5729). -/
def v1_34 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 38 ∧ verseTotal .Greek v1_34 = 5729 := ⟨rfl, rfl⟩

/-- Acts 12:23 (Pym 97, 12745). -/
def v1_35 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Omega, .Lambda, .Eta, .Kappa, .Omicron, .Beta, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Psi, .Upsilon, .Xi, .Epsilon, .Nu]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 97 ∧ verseTotal .Greek v1_35 = 12745 := ⟨rfl, rfl⟩

/-- Acts 12:24 (Pym 35, 3268). -/
def v1_36 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 35 ∧ verseTotal .Greek v1_36 = 3268 := ⟨rfl, rfl⟩

/-- Acts 12:25 (Pym 107, 10234). -/
def v1_37 : VerseOf .Greek := [
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .Nu]
  ]
theorem v1_37_pair : verseCount .Greek v1_37 = 107 ∧ verseTotal .Greek v1_37 = 10234 := ⟨rfl, rfl⟩

/-- Acts 13:1 (Pym 160, 17013). -/
def v1_38 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Nu, .Iota, .Gamma, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Upsilon, .Kappa, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Nu, .Alpha, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_38_pair : verseCount .Greek v1_38 = 160 ∧ verseTotal .Greek v1_38 = 17013 := ⟨rfl, rfl⟩

/-- Acts 13:2 (Pym 125, 16008). -/
def v1_39 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Delta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_39_pair : verseCount .Greek v1_39 = 125 ∧ verseTotal .Greek v1_39 = 16008 := ⟨rfl, rfl⟩

/-- Acts 13:3 (Pym 67, 7376). -/
def v1_40 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_40_pair : verseCount .Greek v1_40 = 67 ∧ verseTotal .Greek v1_40 = 7376 := ⟨rfl, rfl⟩

/-- Acts 13:4 (Pym 92, 9190). -/
def v1_41 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Kappa, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Pi, .Rho, .Omicron, .Nu]
  ]
theorem v1_41_pair : verseCount .Greek v1_41 = 92 ∧ verseTotal .Greek v1_41 = 9190 := ⟨rfl, rfl⟩

/-- Acts 13:5 (Pym 100, 10572). -/
def v1_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Lambda, .Alpha, .Mu, .Iota, .Nu, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_42_pair : verseCount .Greek v1_42 = 100 ∧ verseTotal .Greek v1_42 = 10572 := ⟨rfl, rfl⟩

/-- Acts 13:6 (Pym 87, 9386). -/
def v1_43 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Pi, .Alpha, .Phi, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Alpha, .Gamma, .Omicron, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Nu],
    [.Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Beta, .Alpha, .Rho, .Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_43_pair : verseCount .Greek v1_43 = 87 ∧ verseTotal .Greek v1_43 = 9386 := ⟨rfl, rfl⟩

/-- Acts 13:7 (Pym 108, 14436). -/
def v1_44 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Upsilon, .Pi, .Alpha, .Tau, .Omega],
    [.Sigma, .Epsilon, .Rho, .Gamma, .Iota, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_44_pair : verseCount .Greek v1_44 = 108 ∧ verseTotal .Greek v1_44 = 14436 := ⟨rfl, rfl⟩

/-- Acts 13:8 (Pym 103, 13746). -/
def v1_45 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Mu, .Alpha, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Upsilon, .Pi, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_45_pair : verseCount .Greek v1_45 = 103 ∧ verseTotal .Greek v1_45 = 13746 := ⟨rfl, rfl⟩

/-- Acts 13:9 (Pym 56, 5767). -/
def v1_46 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_46_pair : verseCount .Greek v1_46 = 56 ∧ verseTotal .Greek v1_46 = 5767 := ⟨rfl, rfl⟩

/-- Acts 13:10 (Pym 115, 13758). -/
def v1_47 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omega],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Rho, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Iota, .Epsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Sigma, .Eta],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_47_pair : verseCount .Greek v1_47 = 115 ∧ verseTotal .Greek v1_47 = 13758 := ⟨rfl, rfl⟩

/-- Acts 13:11 (Pym 129, 15609). -/
def v1_48 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Eta],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Chi, .Lambda, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_48_pair : verseCount .Greek v1_48 = 129 ∧ verseTotal .Greek v1_48 = 15609 := ⟨rfl, rfl⟩

/-- Acts 13:12 (Pym 70, 8524). -/
def v1_49 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Upsilon, .Pi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_49_pair : verseCount .Greek v1_49 = 70 ∧ verseTotal .Greek v1_49 = 8524 := ⟨rfl, rfl⟩

/-- Acts 13:13 (Pym 110, 14050). -/
def v1_50 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Phi, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Gamma, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Mu, .Phi, .Upsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_50_pair : verseCount .Greek v1_50 = 110 ∧ verseTotal .Greek v1_50 = 14050 := ⟨rfl, rfl⟩

/-- Acts 13:14 (Pym 119, 11564). -/
def v1_51 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu]
  ]
theorem v1_51_pair : verseCount .Greek v1_51 = 119 ∧ verseTotal .Greek v1_51 = 11564 := ⟨rfl, rfl⟩

/-- Acts 13:15 (Pym 145, 17673). -/
def v1_52 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_52_pair : verseCount .Greek v1_52 = 145 ∧ verseTotal .Greek v1_52 = 17673 := ⟨rfl, rfl⟩

/-- Acts 13:16 (Pym 86, 7604). -/
def v1_53 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Epsilon, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_53_pair : verseCount .Greek v1_53 = 86 ∧ verseTotal .Greek v1_53 = 7604 := ⟨rfl, rfl⟩

/-- Acts 13:17 (Pym 131, 16915). -/
def v1_54 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Gamma, .Eta],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Beta, .Rho, .Alpha, .Chi, .Iota, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_54_pair : verseCount .Greek v1_54 = 131 ∧ verseTotal .Greek v1_54 = 16915 := ⟨rfl, rfl⟩

/-- Acts 13:18 (Pym 54, 7781). -/
def v1_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha, .Epsilon, .Tau, .Eta],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Tau, .Rho, .Omicron, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v1_55_pair : verseCount .Greek v1_55 = 54 ∧ verseTotal .Greek v1_55 = 7781 := ⟨rfl, rfl⟩

/-- Acts 13:19 (Pym 55, 5120). -/
def v1_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Gamma, .Eta],
    [.Chi, .Alpha, .Nu, .Alpha, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_56_pair : verseCount .Greek v1_56 = 55 ∧ verseTotal .Greek v1_56 = 5120 := ⟨rfl, rfl⟩

/-- Acts 13:20 (Pym 77, 10667). -/
def v1_57 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Sigma, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Omicron, .Upsilon, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_57_pair : verseCount .Greek v1_57 = 77 ∧ verseTotal .Greek v1_57 = 10667 := ⟨rfl, rfl⟩

/-- Acts 13:21 (Pym 93, 8489). -/
def v1_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Nu, .Iota, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_58_pair : verseCount .Greek v1_58 = 93 ∧ verseTotal .Greek v1_58 = 8489 := ⟨rfl, rfl⟩

/-- Acts 13:22 (Pym 139, 13385). -/
def v1_59 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Sigma, .Sigma, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_59_pair : verseCount .Greek v1_59 = 139 ∧ verseTotal .Greek v1_59 = 13385 := ⟨rfl, rfl⟩

/-- Acts 13:23 (Pym 65, 7986). -/
def v1_60 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_60_pair : verseCount .Greek v1_60 = 65 ∧ verseTotal .Greek v1_60 = 7986 := ⟨rfl, rfl⟩

/-- Acts 13:24 (Pym 79, 11360). -/
def v1_61 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Omicron, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v1_61_pair : verseCount .Greek v1_61 = 79 ∧ verseTotal .Greek v1_61 = 11360 := ⟨rfl, rfl⟩

/-- Acts 13:25 (Pym 118, 13557). -/
def v1_62 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Rho, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v1_62_pair : verseCount .Greek v1_62 = 118 ∧ verseTotal .Greek v1_62 = 13557 := ⟨rfl, rfl⟩

/-- Acts 13:26 (Pym 94, 9357). -/
def v1_63 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta]
  ]
theorem v1_63_pair : verseCount .Greek v1_63 = 94 ∧ verseTotal .Greek v1_63 = 9357 := ⟨rfl, rfl⟩

/-- Acts 13:27 (Pym 137, 17847). -/
def v1_64 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Nu, .Omicron, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v1_64_pair : verseCount .Greek v1_64 = 137 ∧ verseTotal .Greek v1_64 = 17847 := ⟨rfl, rfl⟩

/-- Acts 13:28 (Pym 63, 5066). -/
def v1_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_65_pair : verseCount .Greek v1_65 = 63 ∧ verseTotal .Greek v1_65 = 5066 := ⟨rfl, rfl⟩

/-- Acts 13:29 (Pym 76, 7104). -/
def v1_66 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v1_66_pair : verseCount .Greek v1_66 = 76 ∧ verseTotal .Greek v1_66 = 7104 := ⟨rfl, rfl⟩

/-- Acts 13:30 (Pym 27, 2415). -/
def v1_67 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v1_67_pair : verseCount .Greek v1_67 = 27 ∧ verseTotal .Greek v1_67 = 2415 := ⟨rfl, rfl⟩

/-- Acts 13:31 (Pym 107, 12609). -/
def v1_68 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Omega, .Phi, .Theta, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v1_68_pair : verseCount .Greek v1_68 = 107 ∧ verseTotal .Greek v1_68 = 12609 := ⟨rfl, rfl⟩

/-- Acts 13:32 (Pym 63, 4458). -/
def v1_69 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu]
  ]
theorem v1_69_pair : verseCount .Greek v1_69 = 63 ∧ verseTotal .Greek v1_69 = 4458 := ⟨rfl, rfl⟩

/-- Acts 13:33 (Pym 120, 17238). -/
def v1_70 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Psi, .Alpha, .Lambda, .Mu, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Kappa, .Alpha],
    [.Sigma, .Epsilon]
  ]
theorem v1_70_pair : verseCount .Greek v1_70 = 120 ∧ verseTotal .Greek v1_70 = 17238 := ⟨rfl, rfl⟩

/-- Acts 13:34 (Pym 105, 13213). -/
def v1_71 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Omicron, .Sigma, .Iota, .Alpha],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Alpha]
  ]
theorem v1_71_pair : verseCount .Greek v1_71 = 105 ∧ verseTotal .Greek v1_71 = 13213 := ⟨rfl, rfl⟩

/-- Acts 13:35 (Pym 53, 5746). -/
def v1_72 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu]
  ]
theorem v1_72_pair : verseCount .Greek v1_72 = 53 ∧ verseTotal .Greek v1_72 = 5746 := ⟨rfl, rfl⟩

/-- Acts 13:36 (Pym 101, 9187). -/
def v1_73 : VerseOf .Greek := [
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Epsilon, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu]
  ]
theorem v1_73_pair : verseCount .Greek v1_73 = 101 ∧ verseTotal .Greek v1_73 = 9187 := ⟨rfl, rfl⟩

/-- Acts 13:37 (Pym 33, 1973). -/
def v1_74 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Phi, .Theta, .Omicron, .Rho, .Alpha, .Nu]
  ]
theorem v1_74_pair : verseCount .Greek v1_74 = 33 ∧ verseTotal .Greek v1_74 = 1973 := ⟨rfl, rfl⟩

/-- Acts 13:38 (Pym 124, 18118). -/
def v1_75 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_75_pair : verseCount .Greek v1_75 = 124 ∧ verseTotal .Greek v1_75 = 18118 := ⟨rfl, rfl⟩

/-- Acts 13:39 (Pym 29, 4947). -/
def v1_76 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_76_pair : verseCount .Greek v1_76 = 29 ∧ verseTotal .Greek v1_76 = 4947 := ⟨rfl, rfl⟩

/-- Acts 13:40 (Pym 44, 3744). -/
def v1_77 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_77_pair : verseCount .Greek v1_77 = 44 ∧ verseTotal .Greek v1_77 = 3744 := ⟨rfl, rfl⟩

/-- Acts 13:41 (Pym 121, 11500). -/
def v1_78 : VerseOf .Greek := [
    [.Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Eta, .Gamma, .Eta, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_78_pair : verseCount .Greek v1_78 = 121 ∧ verseTotal .Greek v1_78 = 11500 := ⟨rfl, rfl⟩

/-- Acts 13:42 (Pym 72, 8560). -/
def v1_79 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Iota, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_79_pair : verseCount .Greek v1_79 = 72 ∧ verseTotal .Greek v1_79 = 8560 := ⟨rfl, rfl⟩

/-- Acts 13:43 (Pym 158, 22790). -/
def v1_80 : VerseOf .Greek := [
    [.Lambda, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_80_pair : verseCount .Greek v1_80 = 158 ∧ verseTotal .Greek v1_80 = 22790 := ⟨rfl, rfl⟩

/-- Acts 13:44 (Pym 66, 10084). -/
def v1_81 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Sigma, .Chi, .Epsilon, .Delta, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_81_pair : verseCount .Greek v1_81 = 66 ∧ verseTotal .Greek v1_81 = 10084 := ⟨rfl, rfl⟩

/-- Acts 13:45 (Pym 93, 10117). -/
def v1_82 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_82_pair : verseCount .Greek v1_82 = 93 ∧ verseTotal .Greek v1_82 = 10117 := ⟨rfl, rfl⟩

/-- Acts 13:46 (Pym 169, 17190). -/
def v1_83 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Alpha, .Pi, .Omega, .Theta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Xi, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta]
  ]
theorem v1_83_pair : verseCount .Greek v1_83 = 169 ∧ verseTotal .Greek v1_83 = 17190 := ⟨rfl, rfl⟩

/-- Acts 13:47 (Pym 86, 13073). -/
def v1_84 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Tau, .Alpha, .Lambda, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Kappa, .Alpha],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v1_84_pair : verseCount .Greek v1_84 = 86 ∧ verseTotal .Greek v1_84 = 13073 := ⟨rfl, rfl⟩

/-- Acts 13:48 (Pym 96, 9587). -/
def v1_85 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v1_85_pair : verseCount .Greek v1_85 = 96 ∧ verseTotal .Greek v1_85 = 9587 := ⟨rfl, rfl⟩

/-- Acts 13:49 (Pym 40, 5752). -/
def v1_86 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v1_86_pair : verseCount .Greek v1_86 = 40 ∧ verseTotal .Greek v1_86 = 5752 := ⟨rfl, rfl⟩

/-- Acts 13:50 (Pym 153, 19185). -/
def v1_87 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Omega, .Tau, .Rho, .Upsilon, .Nu, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_87_pair : verseCount .Greek v1_87 = 153 ∧ verseTotal .Greek v1_87 = 19185 := ⟨rfl, rfl⟩

/-- Acts 13:51 (Pym 60, 6143). -/
def v1_88 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Tau, .Iota, .Nu, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Nu, .Iota, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v1_88_pair : verseCount .Greek v1_88 = 60 ∧ verseTotal .Greek v1_88 = 6143 := ⟨rfl, rfl⟩

/-- Acts 13:52 (Pym 43, 4430). -/
def v1_89 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_89_pair : verseCount .Greek v1_89 = 43 ∧ verseTotal .Greek v1_89 = 4430 := ⟨rfl, rfl⟩

/-- Acts 14:1 (Pym 126, 17426). -/
def v1_90 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal]
  ]
theorem v1_90_pair : verseCount .Greek v1_90 = 126 ∧ verseTotal .Greek v1_90 = 17426 := ⟨rfl, rfl⟩

/-- Acts 14:2 (Pym 74, 10251). -/
def v1_91 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Pi, .Eta, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu]
  ]
theorem v1_91_pair : verseCount .Greek v1_91 = 74 ∧ verseTotal .Greek v1_91 = 10251 := ⟨rfl, rfl⟩

/-- Acts 14:3 (Pym 133, 20066). -/
def v1_92 : VerseOf .Greek := [
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Psi, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Tau, .Omega],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_92_pair : verseCount .Greek v1_92 = 133 ∧ verseTotal .Greek v1_92 = 20066 := ⟨rfl, rfl⟩

/-- Acts 14:4 (Pym 75, 8321). -/
def v1_93 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_93_pair : verseCount .Greek v1_93 = 75 ∧ verseTotal .Greek v1_93 = 8321 := ⟨rfl, rfl⟩

/-- Acts 14:5 (Pym 83, 12187). -/
def v1_94 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Rho, .Mu, .Eta],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_94_pair : verseCount .Greek v1_94 = 83 ∧ verseTotal .Greek v1_94 = 12187 := ⟨rfl, rfl⟩

/-- Acts 14:6 (Pym 74, 8524). -/
def v1_95 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Upsilon, .Kappa, .Alpha, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Rho, .Beta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Nu]
  ]
theorem v1_95_pair : verseCount .Greek v1_95 = 74 ∧ verseTotal .Greek v1_95 = 8524 := ⟨rfl, rfl⟩

/-- Acts 14:7 (Pym 24, 1024). -/
def v1_96 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_96_pair : verseCount .Greek v1_96 = 24 ∧ verseTotal .Greek v1_96 = 1024 := ⟨rfl, rfl⟩

/-- Acts 14:8 (Pym 91, 10497). -/
def v1_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Chi, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_97_pair : verseCount .Greek v1_97 = 91 ∧ verseTotal .Greek v1_97 = 10497 := ⟨rfl, rfl⟩

/-- Acts 14:9 (Pym 74, 11626). -/
def v1_98 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_98_pair : verseCount .Greek v1_98 = 74 ∧ verseTotal .Greek v1_98 = 11626 := ⟨rfl, rfl⟩

/-- Acts 14:10 (Pym 64, 5780). -/
def v1_99 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v1_99_pair : verseCount .Greek v1_99 = 64 ∧ verseTotal .Greek v1_99 = 5780 := ⟨rfl, rfl⟩

/-- Acts 14:11 (Pym 111, 12737). -/
def v1_100 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Upsilon, .Kappa, .Alpha, .Omicron, .Nu, .Iota, .Sigma, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_100_pair : verseCount .Greek v1_100 = 111 ∧ verseTotal .Greek v1_100 = 12737 := ⟨rfl, rfl⟩

/-- Acts 14:12 (Pym 70, 6186). -/
def v1_101 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon]
  ]
theorem v1_101_pair : verseCount .Greek v1_101 = 70 ∧ verseTotal .Greek v1_101 = 6186 := ⟨rfl, rfl⟩

/-- Acts 14:13 (Pym 99, 13642). -/
def v1_102 : VerseOf .Greek := [
    [.Omicron],
    [.Tau, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Epsilon, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Theta, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v1_102_pair : verseCount .Greek v1_102 = 99 ∧ verseTotal .Greek v1_102 = 13642 := ⟨rfl, rfl⟩

/-- Acts 14:14 (Pym 95, 9018). -/
def v1_103 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Rho, .Rho, .Eta, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Eta, .Delta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_103_pair : verseCount .Greek v1_103 = 95 ∧ verseTotal .Greek v1_103 = 9018 := ⟨rfl, rfl⟩

/-- Acts 14:15 (Pym 189, 19040). -/
def v1_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Pi, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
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
theorem v1_104_pair : verseCount .Greek v1_104 = 189 ∧ verseTotal .Greek v1_104 = 19040 := ⟨rfl, rfl⟩

/-- Acts 14:16 (Pym 68, 7377). -/
def v1_105 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omega, .Chi, .Eta, .Mu, .Epsilon, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_105_pair : verseCount .Greek v1_105 = 68 ∧ verseTotal .Greek v1_105 = 7377 := ⟨rfl, rfl⟩

/-- Acts 14:17 (Pym 126, 16930). -/
def v1_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Iota, .Pi, .Lambda, .Omega, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_106_pair : verseCount .Greek v1_106 = 126 ∧ verseTotal .Greek v1_106 = 16930 := ⟨rfl, rfl⟩

/-- Acts 14:18 (Pym 57, 7717). -/
def v1_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Theta, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_107_pair : verseCount .Greek v1_107 = 57 ∧ verseTotal .Greek v1_107 = 7717 := ⟨rfl, rfl⟩

/-- Acts 14:19 (Pym 127, 13400). -/
def v1_108 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v1_108_pair : verseCount .Greek v1_108 = 127 ∧ verseTotal .Greek v1_108 = 13400 := ⟨rfl, rfl⟩

/-- Acts 14:20 (Pym 95, 11255). -/
def v1_109 : VerseOf .Greek := [
    [.Kappa, .Upsilon, .Kappa, .Lambda, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Rho, .Beta, .Eta, .Nu]
  ]
theorem v1_109_pair : verseCount .Greek v1_109 = 95 ∧ verseTotal .Greek v1_109 = 11255 := ⟨rfl, rfl⟩

/-- Acts 14:21 (Pym 107, 9549). -/
def v1_110 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_110_pair : verseCount .Greek v1_110 = 107 ∧ verseTotal .Greek v1_110 = 9549 := ⟨rfl, rfl⟩

/-- Acts 14:22 (Pym 121, 14299). -/
def v1_111 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Eta, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_111_pair : verseCount .Greek v1_111 = 121 ∧ verseTotal .Greek v1_111 = 14299 := ⟨rfl, rfl⟩

/-- Acts 14:23 (Pym 113, 14468). -/
def v1_112 : VerseOf .Greek := [
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Tau, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu]
  ]
theorem v1_112_pair : verseCount .Greek v1_112 = 113 ∧ verseTotal .Greek v1_112 = 14468 := ⟨rfl, rfl⟩

/-- Acts 14:24 (Pym 44, 3289). -/
def v1_113 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Mu, .Phi, .Upsilon, .Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v1_113_pair : verseCount .Greek v1_113 = 44 ∧ verseTotal .Greek v1_113 = 3289 := ⟨rfl, rfl⟩

/-- Acts 14:25 (Pym 49, 3250). -/
def v1_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Gamma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Tau, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_114_pair : verseCount .Greek v1_114 = 49 ∧ verseTotal .Greek v1_114 = 3250 := ⟨rfl, rfl⟩

/-- Acts 14:26 (Pym 87, 7857). -/
def v1_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v1_115_pair : verseCount .Greek v1_115 = 87 ∧ verseTotal .Greek v1_115 = 7857 := ⟨rfl, rfl⟩

/-- Acts 14:27 (Pym 112, 9437). -/
def v1_116 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Theta, .Upsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_116_pair : verseCount .Greek v1_116 = 112 ∧ verseTotal .Greek v1_116 = 9437 := ⟨rfl, rfl⟩

/-- Acts 14:28 (Pym 41, 4022). -/
def v1_117 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Beta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_117_pair : verseCount .Greek v1_117 = 41 ∧ verseTotal .Greek v1_117 = 4022 := ⟨rfl, rfl⟩

/-- Acts 15:1 (Pym 104, 13725). -/
def v1_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Mu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Epsilon, .Theta, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_118_pair : verseCount .Greek v1_118 = 104 ∧ verseTotal .Greek v1_118 = 13725 := ⟨rfl, rfl⟩

/-- Acts 15:2 (Pym 189, 23693). -/
def v1_119 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Alpha, .Xi, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_119_pair : verseCount .Greek v1_119 = 189 ∧ verseTotal .Greek v1_119 = 23693 := ⟨rfl, rfl⟩

/-- Acts 15:3 (Pym 142, 14459). -/
def v1_120 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Mu, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Delta, .Iota, .Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_120_pair : verseCount .Greek v1_120 = 142 ∧ verseTotal .Greek v1_120 = 14459 := ⟨rfl, rfl⟩

/-- Acts 15:4 (Pym 123, 13271). -/
def v1_121 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Epsilon, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_121_pair : verseCount .Greek v1_121 = 123 ∧ verseTotal .Greek v1_121 = 13271 := ⟨rfl, rfl⟩

/-- Acts 15:5 (Pym 126, 16410). -/
def v1_122 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_122_pair : verseCount .Greek v1_122 = 126 ∧ verseTotal .Greek v1_122 = 16410 := ⟨rfl, rfl⟩

/-- Acts 15:6 (Pym 62, 7282). -/
def v1_123 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_123_pair : verseCount .Greek v1_123 = 62 ∧ verseTotal .Greek v1_123 = 7282 := ⟨rfl, rfl⟩

/-- Acts 15:7 (Pym 181, 20329). -/
def v1_124 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Phi],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v1_124_pair : verseCount .Greek v1_124 = 181 ∧ verseTotal .Greek v1_124 = 20329 := ⟨rfl, rfl⟩

/-- Acts 15:8 (Pym 69, 7634). -/
def v1_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omicron, .Gamma, .Nu, .Omega, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_125_pair : verseCount .Greek v1_125 = 69 ∧ verseTotal .Greek v1_125 = 7634 := ⟨rfl, rfl⟩

/-- Acts 15:9 (Pym 69, 8253). -/
def v1_126 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_126_pair : verseCount .Greek v1_126 = 69 ∧ verseTotal .Greek v1_126 = 8253 := ⟨rfl, rfl⟩

/-- Acts 15:10 (Pym 107, 12962). -/
def v1_127 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Zeta, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Iota]
  ]
theorem v1_127_pair : verseCount .Greek v1_127 = 107 ∧ verseTotal .Greek v1_127 = 12962 := ⟨rfl, rfl⟩

/-- Acts 15:11 (Pym 67, 7568). -/
def v1_128 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota]
  ]
theorem v1_128_pair : verseCount .Greek v1_128 = 67 ∧ verseTotal .Greek v1_128 = 7568 := ⟨rfl, rfl⟩

/-- Acts 15:12 (Pym 108, 9281). -/
def v1_129 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Iota, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_129_pair : verseCount .Greek v1_129 = 108 ∧ verseTotal .Greek v1_129 = 9281 := ⟨rfl, rfl⟩

/-- Acts 15:13 (Pym 65, 7239). -/
def v1_130 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Sigma, .Iota, .Gamma, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_130_pair : verseCount .Greek v1_130 = 65 ∧ verseTotal .Greek v1_130 = 7239 := ⟨rfl, rfl⟩

/-- Acts 15:14 (Pym 72, 10360). -/
def v1_131 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Xi, .Eta, .Gamma, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_131_pair : verseCount .Greek v1_131 = 72 ∧ verseTotal .Greek v1_131 = 10360 := ⟨rfl, rfl⟩

/-- Acts 15:15 (Pym 51, 9475). -/
def v1_132 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota]
  ]
theorem v1_132_pair : verseCount .Greek v1_132 = 51 ∧ verseTotal .Greek v1_132 = 9475 := ⟨rfl, rfl⟩

/-- Acts 15:16 (Pym 110, 14183). -/
def v1_133 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Pi, .Tau, .Omega, .Kappa, .Upsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_133_pair : verseCount .Greek v1_133 = 110 ∧ verseTotal .Greek v1_133 = 14183 := ⟨rfl, rfl⟩

/-- Acts 15:17 (Pym 118, 15523). -/
def v1_134 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Phi],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_134_pair : verseCount .Greek v1_134 = 118 ∧ verseTotal .Greek v1_134 = 15523 := ⟨rfl, rfl⟩

/-- Acts 15:18 (Pym 14, 2566). -/
def v1_135 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Alpha],
    [.Alpha, .Pi],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_135_pair : verseCount .Greek v1_135 = 14 ∧ verseTotal .Greek v1_135 = 2566 := ⟨rfl, rfl⟩

/-- Acts 15:19 (Pym 62, 8295). -/
def v1_136 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Nu, .Omicron, .Chi, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_136_pair : verseCount .Greek v1_136 = 62 ∧ verseTotal .Greek v1_136 = 8295 := ⟨rfl, rfl⟩

/-- Acts 15:20 (Pym 96, 13026). -/
def v1_137 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Iota, .Sigma, .Gamma, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Iota, .Kappa, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_137_pair : verseCount .Greek v1_137 = 96 ∧ verseTotal .Greek v1_137 = 13026 := ⟨rfl, rfl⟩

/-- Acts 15:21 (Pym 103, 13657). -/
def v1_138 : VerseOf .Greek := [
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_138_pair : verseCount .Greek v1_138 = 103 ∧ verseTotal .Greek v1_138 = 13657 := ⟨rfl, rfl⟩

/-- Acts 15:22 (Pym 188, 19557). -/
def v1_139 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Omicron, .Xi, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Sigma, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_139_pair : verseCount .Greek v1_139 = 188 ∧ verseTotal .Greek v1_139 = 19557 := ⟨rfl, rfl⟩

/-- Acts 15:23 (Pym 124, 13311). -/
def v1_140 : VerseOf .Greek := [
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v1_140_pair : verseCount .Greek v1_140 = 124 ∧ verseTotal .Greek v1_140 = 13311 := ⟨rfl, rfl⟩

/-- Acts 15:24 (Pym 101, 11462). -/
def v1_141 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v1_141_pair : verseCount .Greek v1_141 = 101 ∧ verseTotal .Greek v1_141 = 11462 := ⟨rfl, rfl⟩

/-- Acts 15:25 (Pym 97, 8638). -/
def v1_142 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Omicron, .Xi, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega]
  ]
theorem v1_142_pair : verseCount .Greek v1_142 = 97 ∧ verseTotal .Greek v1_142 = 8638 := ⟨rfl, rfl⟩

/-- Acts 15:26 (Pym 74, 13760). -/
def v1_143 : VerseOf .Greek := [
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Delta, .Omega, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_143_pair : verseCount .Greek v1_143 = 74 ∧ verseTotal .Greek v1_143 = 13760 := ⟨rfl, rfl⟩

/-- Acts 15:27 (Pym 65, 5877). -/
def v1_144 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_144_pair : verseCount .Greek v1_144 = 65 ∧ verseTotal .Greek v1_144 = 5877 := ⟨rfl, rfl⟩

/-- Acts 15:28 (Pym 84, 9794). -/
def v1_145 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Omicron, .Xi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Beta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Epsilon, .SigmaFinal]
  ]
theorem v1_145_pair : verseCount .Greek v1_145 = 84 ∧ verseTotal .Greek v1_145 = 9794 := ⟨rfl, rfl⟩

/-- Acts 15:29 (Pym 90, 11844). -/
def v1_146 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Iota, .Kappa, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon],
    [.Pi, .Rho, .Alpha, .Xi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Rho, .Rho, .Omega, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_146_pair : verseCount .Greek v1_146 = 90 ∧ verseTotal .Greek v1_146 = 11844 := ⟨rfl, rfl⟩

/-- Acts 15:30 (Pym 83, 7802). -/
def v1_147 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v1_147_pair : verseCount .Greek v1_147 = 83 ∧ verseTotal .Greek v1_147 = 7802 := ⟨rfl, rfl⟩

/-- Acts 15:31 (Pym 35, 2562). -/
def v1_148 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_148_pair : verseCount .Greek v1_148 = 35 ∧ verseTotal .Greek v1_148 = 2562 := ⟨rfl, rfl⟩

/-- Acts 15:32 (Pym 88, 8759). -/
def v1_149 : VerseOf .Greek := [
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Alpha, .Nu]
  ]
theorem v1_149_pair : verseCount .Greek v1_149 = 88 ∧ verseTotal .Greek v1_149 = 8759 := ⟨rfl, rfl⟩

/-- Acts 15:33 (Pym 78, 10113). -/
def v1_150 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_150_pair : verseCount .Greek v1_150 = 78 ∧ verseTotal .Greek v1_150 = 10113 := ⟨rfl, rfl⟩

/-- Acts 15:35 (Pym 104, 9545). -/
def v1_151 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Beta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_151_pair : verseCount .Greek v1_151 = 104 ∧ verseTotal .Greek v1_151 = 9545 := ⟨rfl, rfl⟩

/-- Acts 15:36 (Pym 138, 15345). -/
def v1_152 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Psi, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_152_pair : verseCount .Greek v1_152 = 138 ∧ verseTotal .Greek v1_152 = 15345 := ⟨rfl, rfl⟩

/-- Acts 15:37 (Pym 63, 5025). -/
def v1_153 : VerseOf .Greek := [
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .Nu]
  ]
theorem v1_153_pair : verseCount .Greek v1_153 = 63 ∧ verseTotal .Greek v1_153 = 5025 := ⟨rfl, rfl⟩

/-- Acts 15:38 (Pym 99, 11043). -/
def v1_154 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Xi, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Mu, .Phi, .Upsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_154_pair : verseCount .Greek v1_154 = 99 ∧ verseTotal .Greek v1_154 = 11043 := ⟨rfl, rfl⟩

/-- Acts 15:39 (Pym 102, 11268). -/
def v1_155 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Xi, .Upsilon, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Pi, .Rho, .Omicron, .Nu]
  ]
theorem v1_155_pair : verseCount .Greek v1_155 = 102 ∧ verseTotal .Greek v1_155 = 11268 := ⟨rfl, rfl⟩

/-- Acts 15:40 (Pym 72, 8473). -/
def v1_156 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu]
  ]
theorem v1_156_pair : verseCount .Greek v1_156 = 72 ∧ verseTotal .Greek v1_156 = 8473 := ⟨rfl, rfl⟩

/-- Acts 15:41 (Pym 56, 5330). -/
def v1_157 : VerseOf .Greek := [
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Eta, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_157_pair : verseCount .Greek v1_157 = 56 ∧ verseTotal .Greek v1_157 = 5330 := ⟨rfl, rfl⟩

/-- Acts 16:1 (Pym 116, 9708). -/
def v1_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Rho, .Beta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_158_pair : verseCount .Greek v1_158 = 116 ∧ verseTotal .Greek v1_158 = 9708 := ⟨rfl, rfl⟩

/-- Acts 16:2 (Pym 45, 7047). -/
def v1_159 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Tau, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Kappa, .Omicron, .Nu, .Iota, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu]
  ]
theorem v1_159_pair : verseCount .Greek v1_159 = 45 ∧ verseTotal .Greek v1_159 = 7047 := ⟨rfl, rfl⟩

/-- Acts 16:3 (Pym 147, 16987). -/
def v1_160 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Tau, .Epsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu]
  ]
theorem v1_160_pair : verseCount .Greek v1_160 = 147 ∧ verseTotal .Greek v1_160 = 16987 := ⟨rfl, rfl⟩

/-- Acts 16:4 (Pym 117, 15027). -/
def v1_161 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_161_pair : verseCount .Greek v1_161 = 117 ∧ verseTotal .Greek v1_161 = 15027 := ⟨rfl, rfl⟩

/-- Acts 16:5 (Pym 67, 6798). -/
def v1_162 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Iota, .Theta, .Mu, .Omega],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v1_162_pair : verseCount .Greek v1_162 = 67 ∧ verseTotal .Greek v1_162 = 6798 := ⟨rfl, rfl⟩

/-- Acts 16:6 (Pym 89, 9884). -/
def v1_163 : VerseOf .Greek := [
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Phi, .Rho, .Upsilon, .Gamma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Kappa, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Iota, .Alpha]
  ]
theorem v1_163_pair : verseCount .Greek v1_163 = 89 ∧ verseTotal .Greek v1_163 = 9884 := ⟨rfl, rfl⟩

/-- Acts 16:7 (Pym 87, 8022). -/
def v1_164 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Mu, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Iota, .Theta, .Upsilon, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_164_pair : verseCount .Greek v1_164 = 87 ∧ verseTotal .Greek v1_164 = 8022 := ⟨rfl, rfl⟩

/-- Acts 16:8 (Pym 40, 3926). -/
def v1_165 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Alpha]
  ]
theorem v1_165_pair : verseCount .Greek v1_165 = 40 ∧ verseTotal .Greek v1_165 = 3926 := ⟨rfl, rfl⟩

/-- Acts 16:9 (Pym 105, 12241). -/
def v1_166 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omega, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Beta, .Omicron, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_166_pair : verseCount .Greek v1_166 = 105 ∧ verseTotal .Greek v1_166 = 12241 := ⟨rfl, rfl⟩

/-- Acts 16:10 (Pym 110, 9711). -/
def v1_167 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_167_pair : verseCount .Greek v1_167 = 110 ∧ verseTotal .Greek v1_167 = 9711 := ⟨rfl, rfl⟩

/-- Acts 16:11 (Pym 73, 7064). -/
def v1_168 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Delta, .Rho, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Omicron, .Theta, .Rho, .Alpha, .Kappa, .Eta, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v1_168_pair : verseCount .Greek v1_168 = 73 ∧ verseTotal .Greek v1_168 = 7064 := ⟨rfl, rfl⟩

/-- Acts 16:12 (Pym 109, 10441). -/
def v1_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Omega, .Nu, .Iota, .Alpha],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha, .Tau, .Rho, .Iota, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v1_169_pair : verseCount .Greek v1_169 = 109 ∧ verseTotal .Greek v1_169 = 10441 := ⟨rfl, rfl⟩

/-- Acts 16:13 (Pym 123, 12968). -/
def v1_170 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota, .Nu]
  ]
theorem v1_170_pair : verseCount .Greek v1_170 = 123 ∧ verseTotal .Greek v1_170 = 12968 := ⟨rfl, rfl⟩

/-- Acts 16:14 (Pym 134, 15571). -/
def v1_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Lambda, .Upsilon, .Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Omicron, .Pi, .Omega, .Lambda, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Theta, .Upsilon, .Alpha, .Tau, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Epsilon, .Nu],
    [.Eta, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_171_pair : verseCount .Greek v1_171 = 134 ∧ verseTotal .Greek v1_171 = 15571 := ⟨rfl, rfl⟩

/-- Acts 16:15 (Pym 125, 11609). -/
def v1_172 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Beta, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_172_pair : verseCount .Greek v1_172 = 125 ∧ verseTotal .Greek v1_172 = 11609 := ⟨rfl, rfl⟩

/-- Acts 16:16 (Pym 137, 15520). -/
def v1_173 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Pi, .Upsilon, .Theta, .Omega, .Nu, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Nu, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v1_173_pair : verseCount .Greek v1_173 = 137 ∧ verseTotal .Greek v1_173 = 15520 := ⟨rfl, rfl⟩

/-- Acts 16:17 (Pym 126, 16842). -/
def v1_174 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_174_pair : verseCount .Greek v1_174 = 126 ∧ verseTotal .Greek v1_174 = 16842 := ⟨rfl, rfl⟩

/-- Acts 16:18 (Pym 143, 14771). -/
def v1_175 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Pi, .Omicron, .Nu, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha]
  ]
theorem v1_175_pair : verseCount .Greek v1_175 = 143 ∧ verseTotal .Greek v1_175 = 14771 := ⟨rfl, rfl⟩

/-- Acts 16:19 (Pym 121, 11773). -/
def v1_176 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .Lambda, .Kappa, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_176_pair : verseCount .Greek v1_176 = 121 ∧ verseTotal .Greek v1_176 = 11773 := ⟨rfl, rfl⟩

/-- Acts 16:20 (Pym 99, 11887). -/
def v1_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_177_pair : verseCount .Greek v1_177 = 99 ∧ verseTotal .Greek v1_177 = 11887 := ⟨rfl, rfl⟩

/-- Acts 16:21 (Pym 70, 6086). -/
def v1_178 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Theta, .Eta],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_178_pair : verseCount .Greek v1_178 = 70 ∧ verseTotal .Greek v1_178 = 6086 := ⟨rfl, rfl⟩

/-- Acts 16:22 (Pym 82, 9201). -/
def v1_179 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Rho, .Eta, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Rho, .Alpha, .Beta, .Delta, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_179_pair : verseCount .Greek v1_179 = 82 ∧ verseTotal .Greek v1_179 = 9201 := ⟨rfl, rfl⟩

/-- Acts 16:23 (Pym 91, 10810). -/
def v1_180 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_180_pair : verseCount .Greek v1_180 = 91 ∧ verseTotal .Greek v1_180 = 10810 := ⟨rfl, rfl⟩

/-- Acts 16:24 (Pym 96, 12505). -/
def v1_181 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Sigma, .Omega, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Eta, .Sigma, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Xi, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v1_181_pair : verseCount .Greek v1_181 = 96 ∧ verseTotal .Greek v1_181 = 12505 := ⟨rfl, rfl⟩

/-- Acts 16:25 (Pym 85, 9915). -/
def v1_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu, .Upsilon, .Kappa, .Tau, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Mu, .Nu, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Kappa, .Rho, .Omicron, .Omega, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Iota]
  ]
theorem v1_182_pair : verseCount .Greek v1_182 = 85 ∧ verseTotal .Greek v1_182 = 9915 := ⟨rfl, rfl⟩

/-- Acts 16:26 (Pym 116, 13329). -/
def v1_183 : VerseOf .Greek := [
    [.Alpha, .Phi, .Nu, .Omega],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Alpha, .Iota],
    [.Theta, .Upsilon, .Rho, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Sigma, .Mu, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Theta, .Eta]
  ]
theorem v1_183_pair : verseCount .Greek v1_183 = 116 ∧ verseTotal .Greek v1_183 = 13329 := ⟨rfl, rfl⟩

/-- Acts 16:27 (Pym 137, 14914). -/
def v1_184 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Upsilon, .Pi, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_184_pair : verseCount .Greek v1_184 = 137 ∧ verseTotal .Greek v1_184 = 14914 := ⟨rfl, rfl⟩

/-- Acts 16:28 (Pym 75, 8349). -/
def v1_185 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Pi, .Rho, .Alpha, .Xi, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon]
  ]
theorem v1_185_pair : verseCount .Greek v1_185 = 75 ∧ verseTotal .Greek v1_185 = 8349 := ⟨rfl, rfl⟩

/-- Acts 16:29 (Pym 70, 8842). -/
def v1_186 : VerseOf .Greek := [
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .Tau, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Pi, .Eta, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Rho, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Lambda, .Alpha]
  ]
theorem v1_186_pair : verseCount .Greek v1_186 = 70 ∧ verseTotal .Greek v1_186 = 8842 := ⟨rfl, rfl⟩

/-- Acts 16:30 (Pym 50, 6967). -/
def v1_187 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Phi, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Theta, .Omega]
  ]
theorem v1_187_pair : verseCount .Greek v1_187 = 50 ∧ verseTotal .Greek v1_187 = 6967 := ⟨rfl, rfl⟩

/-- Acts 16:31 (Pym 59, 6450). -/
def v1_188 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Eta],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_188_pair : verseCount .Greek v1_188 = 59 ∧ verseTotal .Greek v1_188 = 6450 := ⟨rfl, rfl⟩

/-- Acts 16:32 (Pym 57, 7436). -/
def v1_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_189_pair : verseCount .Greek v1_189 = 57 ∧ verseTotal .Greek v1_189 = 7436 := ⟨rfl, rfl⟩

/-- Acts 16:33 (Pym 101, 12875). -/
def v1_190 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha]
  ]
theorem v1_190_pair : verseCount .Greek v1_190 = 101 ∧ verseTotal .Greek v1_190 = 12875 := ⟨rfl, rfl⟩

/-- Acts 16:34 (Pym 82, 9207). -/
def v1_191 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v1_191_pair : verseCount .Greek v1_191 = 82 ∧ verseTotal .Greek v1_191 = 9207 := ⟨rfl, rfl⟩

/-- Acts 16:35 (Pym 89, 10369). -/
def v1_192 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Upsilon, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_192_pair : verseCount .Greek v1_192 = 89 ∧ verseTotal .Greek v1_192 = 10369 := ⟨rfl, rfl⟩

/-- Acts 16:36 (Pym 122, 12536). -/
def v1_193 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Phi, .Upsilon, .Lambda, .Alpha, .Xi],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Theta, .Eta, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta]
  ]
theorem v1_193_pair : verseCount .Greek v1_193 = 122 ∧ verseTotal .Greek v1_193 = 12536 := ⟨rfl, rfl⟩

/-- Acts 16:37 (Pym 161, 17823). -/
def v1_194 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Eta, .Mu, .Omicron, .Sigma, .Iota, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Lambda, .Alpha, .Theta, .Rho, .Alpha],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v1_194_pair : verseCount .Greek v1_194 = 161 ∧ verseTotal .Greek v1_194 = 17823 := ⟨rfl, rfl⟩

/-- Acts 16:38 (Pym 87, 8857). -/
def v1_195 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Rho, .Alpha, .Beta, .Delta, .Omicron, .Upsilon, .Chi, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_195_pair : verseCount .Greek v1_195 = 87 ∧ verseTotal .Greek v1_195 = 8857 := ⟨rfl, rfl⟩

/-- Acts 16:39 (Pym 68, 7385). -/
def v1_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_196_pair : verseCount .Greek v1_196 = 68 ∧ verseTotal .Greek v1_196 = 7385 := ⟨rfl, rfl⟩

/-- Acts 16:40 (Pym 89, 7783). -/
def v1_197 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Upsilon, .Delta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Nu]
  ]
theorem v1_197_pair : verseCount .Greek v1_197 = 89 ∧ verseTotal .Greek v1_197 = 7783 := ⟨rfl, rfl⟩

/-- Acts 17:1 (Pym 87, 9591). -/
def v1_198 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Delta, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Mu, .Phi, .Iota, .Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Eta, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_198_pair : verseCount .Greek v1_198 = 87 ∧ verseTotal .Greek v1_198 = 9591 := ⟨rfl, rfl⟩

/-- Acts 17:2 (Pym 83, 11609). -/
def v1_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Omega, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega, .Nu]
  ]
theorem v1_199_pair : verseCount .Greek v1_199 = 83 ∧ verseTotal .Greek v1_199 = 11609 := ⟨rfl, rfl⟩

/-- Acts 17:3 (Pym 118, 13056). -/
def v1_200 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_200_pair : verseCount .Greek v1_200 = 118 ∧ verseTotal .Greek v1_200 = 13056 := ⟨rfl, rfl⟩

/-- Acts 17:4 (Pym 118, 18435). -/
def v1_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Lambda, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha, .Iota]
  ]
theorem v1_201_pair : verseCount .Greek v1_201 = 118 ∧ verseTotal .Greek v1_201 = 18435 := ⟨rfl, rfl⟩

/-- Acts 17:5 (Pym 163, 16076). -/
def v1_202 : VerseOf .Greek := [
    [.Zeta, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Iota, .Alpha, .Sigma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Eta, .Mu, .Omicron, .Nu]
  ]
theorem v1_202_pair : verseCount .Greek v1_202 = 163 ∧ verseTotal .Greek v1_202 = 16076 := ⟨rfl, rfl⟩

/-- Acts 17:6 (Pym 124, 14762). -/
def v1_203 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Upsilon, .Rho, .Omicron, .Nu],
    [.Iota, .Alpha, .Sigma, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_203_pair : verseCount .Greek v1_203 = 124 ∧ verseTotal .Greek v1_203 = 14762 := ⟨rfl, rfl⟩

/-- Acts 17:7 (Pym 101, 11181). -/
def v1_204 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Delta, .Epsilon, .Kappa, .Tau, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_204_pair : verseCount .Greek v1_204 = 101 ∧ verseTotal .Greek v1_204 = 11181 := ⟨rfl, rfl⟩

/-- Acts 17:8 (Pym 49, 6274). -/
def v1_205 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_205_pair : verseCount .Greek v1_205 = 49 ∧ verseTotal .Greek v1_205 = 6274 := ⟨rfl, rfl⟩

/-- Acts 17:9 (Pym 59, 7172). -/
def v1_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Sigma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_206_pair : verseCount .Greek v1_206 = 59 ∧ verseTotal .Greek v1_206 = 7172 := ⟨rfl, rfl⟩

/-- Acts 17:10 (Pym 120, 12738). -/
def v1_207 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Epsilon, .Rho, .Omicron, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Pi, .Eta, .Epsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_207_pair : verseCount .Greek v1_207 = 120 ∧ verseTotal .Greek v1_207 = 12738 := ⟨rfl, rfl⟩

/-- Acts 17:11 (Pym 128, 13846). -/
def v1_208 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Eta],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Chi, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_208_pair : verseCount .Greek v1_208 = 128 ∧ verseTotal .Greek v1_208 = 13846 := ⟨rfl, rfl⟩

/-- Acts 17:12 (Pym 83, 12366). -/
def v1_209 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Delta, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota]
  ]
theorem v1_209_pair : verseCount .Greek v1_209 = 83 ∧ verseTotal .Greek v1_209 = 12366 := ⟨rfl, rfl⟩

/-- Acts 17:13 (Pym 133, 14855). -/
def v1_210 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Epsilon, .Rho, .Omicron, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_210_pair : verseCount .Greek v1_210 = 133 ∧ verseTotal .Greek v1_210 = 14855 := ⟨rfl, rfl⟩

/-- Acts 17:14 (Pym 104, 10038). -/
def v1_211 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Sigma, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_211_pair : verseCount .Greek v1_211 = 104 ∧ verseTotal .Greek v1_211 = 10038 := ⟨rfl, rfl⟩

/-- Acts 17:15 (Pym 120, 12959). -/
def v1_212 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Theta, .Eta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Lambda, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Epsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_212_pair : verseCount .Greek v1_212 = 120 ∧ verseTotal .Greek v1_212 = 12959 := ⟨rfl, rfl⟩

/-- Acts 17:16 (Pym 103, 15397). -/
def v1_213 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Omega, .Xi, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v1_213_pair : verseCount .Greek v1_213 = 103 ∧ verseTotal .Greek v1_213 = 15397 := ⟨rfl, rfl⟩

/-- Acts 17:17 (Pym 107, 10497). -/
def v1_214 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_214_pair : verseCount .Greek v1_214 = 107 ∧ verseTotal .Greek v1_214 = 10497 := ⟨rfl, rfl⟩

/-- Acts 17:18 (Pym 181, 19508). -/
def v1_215 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Omicron, .Upsilon, .Rho, .Epsilon, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Omicron, .Iota, .Kappa, .Omega, .Nu],
    [.Phi, .Iota, .Lambda, .Omicron, .Sigma, .Omicron, .Phi, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Xi, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Omicron]
  ]
theorem v1_215_pair : verseCount .Greek v1_215 = 181 ∧ verseTotal .Greek v1_215 = 19508 := ⟨rfl, rfl⟩

/-- Acts 17:19 (Pym 99, 8831). -/
def v1_216 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Epsilon, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta]
  ]
theorem v1_216_pair : verseCount .Greek v1_216 = 99 ∧ verseTotal .Greek v1_216 = 8831 := ⟨rfl, rfl⟩

/-- Acts 17:20 (Pym 77, 7518). -/
def v1_217 : VerseOf .Greek := [
    [.Xi, .Epsilon, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_217_pair : verseCount .Greek v1_217 = 77 ∧ verseTotal .Greek v1_217 = 7518 := ⟨rfl, rfl⟩

/-- Acts 17:21 (Pym 90, 6586). -/
def v1_218 : VerseOf .Greek := [
    [.Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Xi, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v1_218_pair : verseCount .Greek v1_218 = 90 ∧ verseTotal .Greek v1_218 = 6586 := ⟨rfl, rfl⟩

/-- Acts 17:22 (Pym 91, 11350). -/
def v1_219 : VerseOf .Greek := [
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Gamma, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Sigma, .Iota, .Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega]
  ]
theorem v1_219_pair : verseCount .Greek v1_219 = 91 ∧ verseTotal .Greek v1_219 = 11350 := ⟨rfl, rfl⟩

/-- Acts 17:23 (Pym 123, 17851). -/
def v1_220 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Omega, .Rho, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Omega, .Mu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Omicron],
    [.Alpha, .Gamma, .Nu, .Omega, .Sigma, .Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Gamma, .Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_220_pair : verseCount .Greek v1_220 = 123 ∧ verseTotal .Greek v1_220 = 17851 := ⟨rfl, rfl⟩

/-- Acts 17:24 (Pym 100, 12232). -/
def v1_221 : VerseOf .Greek := [
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_221_pair : verseCount .Greek v1_221 = 100 ∧ verseTotal .Greek v1_221 = 12232 := ⟨rfl, rfl⟩

/-- Acts 17:25 (Pym 88, 10852). -/
def v1_222 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Omega, .Nu],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Omicron, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v1_222_pair : verseCount .Greek v1_222 = 88 ∧ verseTotal .Greek v1_222 = 10852 := ⟨rfl, rfl⟩

/-- Acts 17:26 (Pym 124, 14373). -/
def v1_223 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_223_pair : verseCount .Greek v1_223 = 124 ∧ verseTotal .Greek v1_223 = 14373 := ⟨rfl, rfl⟩

/-- Acts 17:27 (Pym 86, 8757). -/
def v1_224 : VerseOf .Greek := [
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Gamma, .Epsilon],
    [.Psi, .Eta, .Lambda, .Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Iota, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_224_pair : verseCount .Greek v1_224 = 86 ∧ verseTotal .Greek v1_224 = 8757 := ⟨rfl, rfl⟩

/-- Acts 17:28 (Pym 89, 10201). -/
def v1_225 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Iota, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v1_225_pair : verseCount .Greek v1_225 = 89 ∧ verseTotal .Greek v1_225 = 10201 := ⟨rfl, rfl⟩

/-- Acts 17:29 (Pym 116, 16166). -/
def v1_226 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omega],
    [.Eta],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omega],
    [.Eta],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Chi, .Alpha, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Epsilon, .Chi, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu]
  ]
theorem v1_226_pair : verseCount .Greek v1_226 = 116 ∧ verseTotal .Greek v1_226 = 16166 := ⟨rfl, rfl⟩

/-- Acts 17:30 (Pym 92, 11355). -/
def v1_227 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .Nu]
  ]
theorem v1_227_pair : verseCount .Greek v1_227 = 92 ∧ verseTotal .Greek v1_227 = 11355 := ⟨rfl, rfl⟩

/-- Acts 17:31 (Pym 115, 11559). -/
def v1_228 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Omega],
    [.Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Chi, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v1_228_pair : verseCount .Greek v1_228 = 115 ∧ verseTotal .Greek v1_228 = 11559 := ⟨rfl, rfl⟩

/-- Acts 17:32 (Pym 81, 8095). -/
def v1_229 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Lambda, .Epsilon, .Upsilon, .Alpha, .Zeta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu]
  ]
theorem v1_229_pair : verseCount .Greek v1_229 = 81 ∧ verseTotal .Greek v1_229 = 8095 := ⟨rfl, rfl⟩

/-- Acts 17:33 (Pym 31, 5079). -/
def v1_230 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_230_pair : verseCount .Greek v1_230 = 31 ∧ verseTotal .Greek v1_230 = 5079 := ⟨rfl, rfl⟩

/-- Acts 17:34 (Pym 106, 10182). -/
def v1_231 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omicron, .Nu, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Rho, .Epsilon, .Omicron, .Pi, .Alpha, .Gamma, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Alpha, .Mu, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_231_pair : verseCount .Greek v1_231 = 106 ∧ verseTotal .Greek v1_231 = 10182 := ⟨rfl, rfl⟩

/-- Acts 18:1 (Pym 45, 6071). -/
def v1_232 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Theta, .Eta, .Nu, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omicron, .Nu]
  ]
theorem v1_232_pair : verseCount .Greek v1_232 = 45 ∧ verseTotal .Greek v1_232 = 6071 := ⟨rfl, rfl⟩

/-- Acts 18:2 (Pym 184, 21867). -/
def v1_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .Nu],
    [.Pi, .Omicron, .Nu, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Alpha, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Tau, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Iota, .Lambda, .Lambda, .Alpha, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Tau, .Epsilon, .Tau, .Alpha, .Chi, .Epsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Delta, .Iota, .Omicron, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_233_pair : verseCount .Greek v1_233 = 184 ∧ verseTotal .Greek v1_233 = 21867 := ⟨rfl, rfl⟩

/-- Acts 18:3 (Pym 72, 5811). -/
def v1_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Mu, .Omicron, .Tau, .Epsilon, .Chi, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Nu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Kappa, .Eta, .Nu, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Tau, .Epsilon, .Chi, .Nu, .Eta]
  ]
theorem v1_234_pair : verseCount .Greek v1_234 = 72 ∧ verseTotal .Greek v1_234 = 5811 := ⟨rfl, rfl⟩

/-- Acts 18:4 (Pym 66, 5337). -/
def v1_235 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v1_235_pair : verseCount .Greek v1_235 = 66 ∧ verseTotal .Greek v1_235 = 5337 := ⟨rfl, rfl⟩

/-- Acts 18:5 (Pym 119, 13982). -/
def v1_236 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon],
    [.Sigma, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Chi, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_236_pair : verseCount .Greek v1_236 = 119 ∧ verseTotal .Greek v1_236 = 13982 := ⟨rfl, rfl⟩

/-- Acts 18:6 (Pym 138, 17828). -/
def v1_237 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Tau, .Iota, .Nu, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_237_pair : verseCount .Greek v1_237 = 138 ∧ verseTotal .Greek v1_237 = 17828 := ⟨rfl, rfl⟩

/-- Acts 18:7 (Pym 106, 10505). -/
def v1_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Iota, .Tau, .Iota, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Mu, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta]
  ]
theorem v1_238_pair : verseCount .Greek v1_238 = 106 ∧ verseTotal .Greek v1_238 = 10505 := ⟨rfl, rfl⟩

/-- Acts 18:8 (Pym 110, 17355). -/
def v1_239 : VerseOf .Greek := [
    [.Kappa, .Rho, .Iota, .Sigma, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Sigma, .Upsilon, .Nu],
    [.Omicron, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Iota, .Omega, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v1_239_pair : verseCount .Greek v1_239 = 110 ∧ verseTotal .Greek v1_239 = 17355 := ⟨rfl, rfl⟩

/-- Acts 18:9 (Pym 67, 7884). -/
def v1_240 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Delta, .Iota],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Iota, .Omega, .Pi, .Eta, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v1_240_pair : verseCount .Greek v1_240 = 67 ∧ verseTotal .Greek v1_240 = 7884 := ⟨rfl, rfl⟩

/-- Acts 18:10 (Pym 88, 9615). -/
def v1_241 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omega, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v1_241_pair : verseCount .Greek v1_241 = 88 ∧ verseTotal .Greek v1_241 = 9615 := ⟨rfl, rfl⟩

/-- Acts 18:11 (Pym 59, 5612). -/
def v1_242 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_242_pair : verseCount .Greek v1_242 = 59 ∧ verseTotal .Greek v1_242 = 5612 := ⟨rfl, rfl⟩

/-- Acts 18:12 (Pym 96, 11018). -/
def v1_243 : VerseOf .Greek := [
    [.Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Upsilon, .Pi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Eta, .Mu, .Alpha]
  ]
theorem v1_243_pair : verseCount .Greek v1_243 = 96 ∧ verseTotal .Greek v1_243 = 11018 := ⟨rfl, rfl⟩

/-- Acts 18:13 (Pym 65, 6802). -/
def v1_244 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Epsilon, .Beta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_244_pair : verseCount .Greek v1_244 = 65 ∧ verseTotal .Greek v1_244 = 6802 := ⟨rfl, rfl⟩

/-- Acts 18:14 (Pym 133, 13484). -/
def v1_245 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Mu, .Alpha],
    [.Tau, .Iota],
    [.Eta],
    [.Rho, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .Rho, .Gamma, .Eta, .Mu, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Nu],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Chi, .Omicron, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_245_pair : verseCount .Greek v1_245 = 133 ∧ verseTotal .Greek v1_245 = 13484 := ⟨rfl, rfl⟩

/-- Acts 18:15 (Pym 96, 11841). -/
def v1_246 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_246_pair : verseCount .Greek v1_246 = 96 ∧ verseTotal .Greek v1_246 = 11841 := ⟨rfl, rfl⟩

/-- Acts 18:16 (Pym 30, 3319). -/
def v1_247 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_247_pair : verseCount .Greek v1_247 = 30 ∧ verseTotal .Greek v1_247 = 3319 := ⟨rfl, rfl⟩

/-- Acts 18:17 (Pym 100, 12852). -/
def v1_248 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega],
    [.Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Omega, .Nu, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Epsilon, .Nu]
  ]
theorem v1_248_pair : verseCount .Greek v1_248 = 100 ∧ verseTotal .Greek v1_248 = 12852 := ⟨rfl, rfl⟩

/-- Acts 18:18 (Pym 149, 14029). -/
def v1_249 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Iota, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Epsilon, .Gamma, .Chi, .Rho, .Epsilon, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Chi, .Eta, .Nu]
  ]
theorem v1_249_pair : verseCount .Greek v1_249 = 149 ∧ verseTotal .Greek v1_249 = 14029 := ⟨rfl, rfl⟩

/-- Acts 18:19 (Pym 96, 10457). -/
def v1_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_250_pair : verseCount .Greek v1_250 = 96 ∧ verseTotal .Greek v1_250 = 10457 := ⟨rfl, rfl⟩

/-- Acts 18:20 (Pym 50, 7452). -/
def v1_251 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Omega, .Tau, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_251_pair : verseCount .Greek v1_251 = 50 ∧ verseTotal .Greek v1_251 = 7452 := ⟨rfl, rfl⟩

/-- Acts 18:21 (Pym 78, 9294). -/
def v1_252 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Mu, .Psi, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_252_pair : verseCount .Greek v1_252 = 78 ∧ verseTotal .Greek v1_252 = 9294 := ⟨rfl, rfl⟩

/-- Acts 18:22 (Pym 75, 5343). -/
def v1_253 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Omicron, .Chi, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_253_pair : verseCount .Greek v1_253 = 75 ∧ verseTotal .Greek v1_253 = 5343 := ⟨rfl, rfl⟩

/-- Acts 18:23 (Pym 97, 10588). -/
def v1_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Kappa, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Upsilon, .Gamma, .Iota, .Alpha, .Nu],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_254_pair : verseCount .Greek v1_254 = 97 ∧ verseTotal .Greek v1_254 = 10588 := ⟨rfl, rfl⟩

/-- Acts 18:24 (Pym 96, 10850). -/
def v1_255 : VerseOf .Greek := [
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Lambda, .Omicron, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_255_pair : verseCount .Greek v1_255 = 96 ∧ verseTotal .Greek v1_255 = 10850 := ⟨rfl, rfl⟩

/-- Acts 18:25 (Pym 123, 14725). -/
def v1_256 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Epsilon, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_256_pair : verseCount .Greek v1_256 = 123 ∧ verseTotal .Greek v1_256 = 14725 := ⟨rfl, rfl⟩

/-- Acts 18:26 (Pym 132, 14539). -/
def v1_257 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Iota, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_257_pair : verseCount .Greek v1_257 = 132 ∧ verseTotal .Greek v1_257 = 14539 := ⟨rfl, rfl⟩

/-- Acts 18:27 (Pym 153, 15580). -/
def v1_258 : VerseOf .Greek := [
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_258_pair : verseCount .Greek v1_258 = 153 ∧ verseTotal .Greek v1_258 = 15580 := ⟨rfl, rfl⟩

/-- Acts 18:28 (Pym 87, 10941). -/
def v1_259 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Tau, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Alpha, .Tau, .Eta, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Eta, .Mu, .Omicron, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_259_pair : verseCount .Greek v1_259 = 87 ∧ verseTotal .Greek v1_259 = 10941 := ⟨rfl, rfl⟩

/-- Acts 19:1 (Pym 102, 9949). -/
def v1_260 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Nu, .Omega, .Tau, .Epsilon, .Rho, .Iota, .Kappa, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_260_pair : verseCount .Greek v1_260 = 102 ∧ verseTotal .Greek v1_260 = 9949 := ⟨rfl, rfl⟩

/-- Acts 19:2 (Pym 95, 9079). -/
def v1_261 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta],
    [.Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v1_261_pair : verseCount .Greek v1_261 = 95 ∧ verseTotal .Greek v1_261 = 9079 := ⟨rfl, rfl⟩

/-- Acts 19:3 (Pym 55, 5255). -/
def v1_262 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha]
  ]
theorem v1_262_pair : verseCount .Greek v1_262 = 55 ∧ verseTotal .Greek v1_262 = 5255 := ⟨rfl, rfl⟩

/-- Acts 19:4 (Pym 114, 14957). -/
def v1_263 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_263_pair : verseCount .Greek v1_263 = 114 ∧ verseTotal .Greek v1_263 = 14957 := ⟨rfl, rfl⟩

/-- Acts 19:5 (Pym 48, 5396). -/
def v1_264 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_264_pair : verseCount .Greek v1_264 = 48 ∧ verseTotal .Greek v1_264 = 5396 := ⟨rfl, rfl⟩

/-- Acts 19:6 (Pym 91, 11320). -/
def v1_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Tau, .Epsilon],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu]
  ]
theorem v1_265_pair : verseCount .Greek v1_265 = 91 ∧ verseTotal .Greek v1_265 = 11320 := ⟨rfl, rfl⟩

/-- Acts 19:7 (Pym 30, 3193). -/
def v1_266 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v1_266_pair : verseCount .Greek v1_266 = 30 ∧ verseTotal .Greek v1_266 = 3193 := ⟨rfl, rfl⟩

/-- Acts 19:8 (Pym 95, 8991). -/
def v1_267 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Epsilon, .Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Theta, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_267_pair : verseCount .Greek v1_267 = 95 ∧ verseTotal .Greek v1_267 = 8991 := ⟨rfl, rfl⟩

/-- Acts 19:9 (Pym 140, 17006). -/
def v1_268 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Kappa, .Lambda, .Eta, .Rho, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Chi, .Omicron, .Lambda, .Eta],
    [.Tau, .Upsilon, .Rho, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_268_pair : verseCount .Greek v1_268 = 140 ∧ verseTotal .Greek v1_268 = 17006 := ⟨rfl, rfl⟩

/-- Acts 19:10 (Pym 102, 12378). -/
def v1_269 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Tau, .Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v1_269_pair : verseCount .Greek v1_269 = 102 ∧ verseTotal .Greek v1_269 = 12378 := ⟨rfl, rfl⟩

/-- Acts 19:11 (Pym 52, 8402). -/
def v1_270 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Upsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_270_pair : verseCount .Greek v1_270 = 52 ∧ verseTotal .Greek v1_270 = 8402 := ⟨rfl, rfl⟩

/-- Acts 19:12 (Pym 136, 16904). -/
def v1_271 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Phi, .Epsilon, .Rho, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon, .Delta, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Sigma, .Iota, .Mu, .Iota, .Kappa, .Iota, .Nu, .Theta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Lambda, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_271_pair : verseCount .Greek v1_271 = 136 ∧ verseTotal .Greek v1_271 = 16904 := ⟨rfl, rfl⟩

/-- Acts 19:13 (Pym 160, 20448). -/
def v1_272 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Xi, .Omicron, .Rho, .Kappa, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Iota, .Zeta, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_272_pair : verseCount .Greek v1_272 = 160 ∧ verseTotal .Greek v1_272 = 20448 := ⟨rfl, rfl⟩

/-- Acts 19:14 (Pym 55, 7511). -/
def v1_273 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_273_pair : verseCount .Greek v1_273 = 55 ∧ verseTotal .Greek v1_273 = 7511 := ⟨rfl, rfl⟩

/-- Acts 19:15 (Pym 92, 9738). -/
def v1_274 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_274_pair : verseCount .Greek v1_274 = 92 ∧ verseTotal .Greek v1_274 = 9738 := ⟨rfl, rfl⟩

/-- Acts 19:16 (Pym 145, 21195). -/
def v1_275 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Phi, .Upsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_275_pair : verseCount .Greek v1_275 = 145 ∧ verseTotal .Greek v1_275 = 21195 := ⟨rfl, rfl⟩

/-- Acts 19:17 (Pym 137, 15164). -/
def v1_276 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_276_pair : verseCount .Greek v1_276 = 137 ∧ verseTotal .Greek v1_276 = 15164 := ⟨rfl, rfl⟩

/-- Acts 19:18 (Pym 77, 9543). -/
def v1_277 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_277_pair : verseCount .Greek v1_277 = 77 ∧ verseTotal .Greek v1_277 = 9543 := ⟨rfl, rfl⟩

/-- Acts 19:19 (Pym 131, 16388). -/
def v1_278 : VerseOf .Greek := [
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Rho, .Gamma, .Alpha],
    [.Pi, .Rho, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Beta, .Iota, .Beta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Psi, .Eta, .Phi, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v1_278_pair : verseCount .Greek v1_278 = 131 ∧ verseTotal .Greek v1_278 = 16388 := ⟨rfl, rfl⟩

/-- Acts 19:20 (Pym 46, 6866). -/
def v1_279 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Nu]
  ]
theorem v1_279_pair : verseCount .Greek v1_279 = 46 ∧ verseTotal .Greek v1_279 = 6866 := ⟨rfl, rfl⟩

/-- Acts 19:21 (Pym 139, 14145). -/
def v1_280 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Omega, .Mu, .Eta, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_280_pair : verseCount .Greek v1_280 = 139 ∧ verseTotal .Greek v1_280 = 14145 := ⟨rfl, rfl⟩

/-- Acts 19:22 (Pym 97, 11682). -/
def v1_281 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v1_281_pair : verseCount .Greek v1_281 = 97 ∧ verseTotal .Greek v1_281 = 11682 := ⟨rfl, rfl⟩

/-- Acts 19:23 (Pym 56, 5042). -/
def v1_282 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Alpha, .Rho, .Alpha, .Chi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon]
  ]
theorem v1_282_pair : verseCount .Greek v1_282 = 56 ∧ verseTotal .Greek v1_282 = 5042 := ⟨rfl, rfl⟩

/-- Acts 19:24 (Pym 99, 11002). -/
def v1_283 : VerseOf .Greek := [
    [.Delta, .Eta, .Mu, .Eta, .Tau, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Kappa, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Nu, .Alpha, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Chi, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Chi, .Nu, .Iota, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Eta, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v1_283_pair : verseCount .Greek v1_283 = 99 ∧ verseTotal .Greek v1_283 = 11002 := ⟨rfl, rfl⟩

/-- Acts 19:25 (Pym 100, 10409). -/
def v1_284 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Theta, .Rho, .Omicron, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Upsilon, .Pi, .Omicron, .Rho, .Iota, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_284_pair : verseCount .Greek v1_284 = 100 ∧ verseTotal .Greek v1_284 = 10409 := ⟨rfl, rfl⟩

/-- Acts 19:26 (Pym 139, 15423). -/
def v1_285 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Chi, .Epsilon, .Delta, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v1_285_pair : verseCount .Greek v1_285 = 139 ∧ verseTotal .Greek v1_285 = 15423 := ⟨rfl, rfl⟩

/-- Acts 19:27 (Pym 183, 12894). -/
def v1_286 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Epsilon, .Gamma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Epsilon, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Eta],
    [.Alpha, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Sigma, .Epsilon, .Beta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_286_pair : verseCount .Greek v1_286 = 183 ∧ verseTotal .Greek v1_286 = 12894 := ⟨rfl, rfl⟩

/-- Acts 19:28 (Pym 72, 6179). -/
def v1_287 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v1_287_pair : verseCount .Greek v1_287 = 72 ∧ verseTotal .Greek v1_287 = 6179 := ⟨rfl, rfl⟩

/-- Acts 19:29 (Pym 116, 13417). -/
def v1_288 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omega, .Rho, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Theta, .Upsilon, .Mu, .Alpha, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Alpha, .Tau, .Rho, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Rho, .Pi, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Rho, .Chi, .Omicron, .Nu],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Delta, .Eta, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_288_pair : verseCount .Greek v1_288 = 116 ∧ verseTotal .Greek v1_288 = 13417 := ⟨rfl, rfl⟩

/-- Acts 19:30 (Pym 59, 5883). -/
def v1_289 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Eta, .Mu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_289_pair : verseCount .Greek v1_289 = 59 ∧ verseTotal .Greek v1_289 = 5883 := ⟨rfl, rfl⟩

/-- Acts 19:31 (Pym 89, 12201). -/
def v1_290 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Omicron, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Alpha, .Tau, .Rho, .Omicron, .Nu]
  ]
theorem v1_290_pair : verseCount .Greek v1_290 = 89 ∧ verseTotal .Greek v1_290 = 12201 := ⟨rfl, rfl⟩

/-- Acts 19:32 (Pym 95, 7428). -/
def v1_291 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Epsilon, .Chi, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu]
  ]
theorem v1_291_pair : verseCount .Greek v1_291 = 95 ∧ verseTotal .Greek v1_291 = 7428 := ⟨rfl, rfl⟩

/-- Acts 19:33 (Pym 115, 13295). -/
def v1_292 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Epsilon, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Delta, .Eta, .Mu, .Omega]
  ]
theorem v1_292_pair : verseCount .Greek v1_292 = 115 ∧ verseTotal .Greek v1_292 = 13295 := ⟨rfl, rfl⟩

/-- Acts 19:34 (Pym 92, 12034). -/
def v1_293 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Iota, .Alpha],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Iota, .Omega, .Nu]
  ]
theorem v1_293_pair : verseCount .Greek v1_293 = 92 ∧ verseTotal .Greek v1_293 = 12034 := ⟨rfl, rfl⟩

/-- Acts 19:35 (Pym 143, 17831). -/
def v1_294 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Iota, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Nu, .Epsilon, .Omega, .Kappa, .Omicron, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .Pi, .Epsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_294_pair : verseCount .Greek v1_294 = 143 ∧ verseTotal .Greek v1_294 = 17831 := ⟨rfl, rfl⟩

/-- Acts 19:36 (Pym 85, 11307). -/
def v1_295 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Nu, .Tau, .Iota, .Rho, .Rho, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_295_pair : verseCount .Greek v1_295 = 85 ∧ verseTotal .Greek v1_295 = 11307 := ⟨rfl, rfl⟩

/-- Acts 19:37 (Pym 69, 9722). -/
def v1_296 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v1_296_pair : verseCount .Greek v1_296 = 69 ∧ verseTotal .Greek v1_296 = 9722 := ⟨rfl, rfl⟩

/-- Acts 19:38 (Pym 109, 11008). -/
def v1_297 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Eta, .Mu, .Eta, .Tau, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Epsilon, .Chi, .Nu, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Upsilon, .Pi, .Alpha, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_297_pair : verseCount .Greek v1_297 = 109 ∧ verseTotal .Greek v1_297 = 11008 := ⟨rfl, rfl⟩

/-- Acts 19:39 (Pym 55, 5195). -/
def v1_298 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Alpha, .Iota, .Tau, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Nu, .Nu, .Omicron, .Mu, .Omega],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_298_pair : verseCount .Greek v1_298 = 55 ∧ verseTotal .Greek v1_298 = 5195 := ⟨rfl, rfl⟩

/-- Acts 19:40 (Pym 160, 17626). -/
def v1_299 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v1_299_pair : verseCount .Greek v1_299 = 160 ∧ verseTotal .Greek v1_299 = 17626 := ⟨rfl, rfl⟩

/-- Acts 20:1 (Pym 114, 9696). -/
def v1_300 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu]
  ]
theorem v1_300_pair : verseCount .Greek v1_300 = 114 ∧ verseTotal .Greek v1_300 = 9696 := ⟨rfl, rfl⟩

/-- Acts 20:2 (Pym 67, 6162). -/
def v1_301 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Lambda, .Alpha, .Delta, .Alpha]
  ]
theorem v1_301_pair : verseCount .Greek v1_301 = 67 ∧ verseTotal .Greek v1_301 = 6162 := ⟨rfl, rfl⟩

/-- Acts 20:3 (Pym 124, 14164). -/
def v1_302 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Omicron, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_302_pair : verseCount .Greek v1_302 = 124 ∧ verseTotal .Greek v1_302 = 14164 := ⟨rfl, rfl⟩

/-- Acts 20:4 (Pym 129, 14804). -/
def v1_303 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Pi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Omega, .Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Upsilon, .Rho, .Rho, .Omicron, .Upsilon],
    [.Beta, .Epsilon, .Rho, .Omicron, .Iota, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Epsilon, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Kappa, .Omicron, .Upsilon, .Nu, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Rho, .Beta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Omicron, .Phi, .Iota, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v1_303_pair : verseCount .Greek v1_303 = 129 ∧ verseTotal .Greek v1_303 = 14804 := ⟨rfl, rfl⟩

/-- Acts 20:5 (Pym 37, 3717). -/
def v1_304 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Iota]
  ]
theorem v1_304_pair : verseCount .Greek v1_304 = 37 ∧ verseTotal .Greek v1_304 = 3717 := ⟨rfl, rfl⟩

/-- Acts 20:6 (Pym 122, 14945). -/
def v1_305 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Rho, .Omega, .Alpha, .Delta, .Alpha],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Psi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v1_305_pair : verseCount .Greek v1_305 = 122 ∧ verseTotal .Greek v1_305 = 14945 := ⟨rfl, rfl⟩

/-- Acts 20:7 (Pym 126, 14474). -/
def v1_306 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Xi, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu, .Upsilon, .Kappa, .Tau, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_306_pair : verseCount .Greek v1_306 = 126 ∧ verseTotal .Greek v1_306 = 14474 := ⟨rfl, rfl⟩

/-- Acts 20:8 (Pym 46, 5470). -/
def v1_307 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omega, .Omega],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v1_307_pair : verseCount .Greek v1_307 = 46 ∧ verseTotal .Greek v1_307 = 5470 := ⟨rfl, rfl⟩

/-- Acts 20:9 (Pym 162, 18225). -/
def v1_308 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Tau, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Nu, .Omega],
    [.Beta, .Alpha, .Theta, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Epsilon, .Chi, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Theta, .Eta],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v1_308_pair : verseCount .Greek v1_308 = 162 ∧ verseTotal .Greek v1_308 = 18225 := ⟨rfl, rfl⟩

/-- Acts 20:10 (Pym 84, 11185). -/
def v1_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Epsilon, .Rho, .Iota, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_309_pair : verseCount .Greek v1_309 = 84 ∧ verseTotal .Greek v1_309 = 11185 := ⟨rfl, rfl⟩

/-- Acts 20:11 (Pym 77, 7523). -/
def v1_310 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Mu, .Iota, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Alpha, .Upsilon, .Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_310_pair : verseCount .Greek v1_310 = 77 ∧ verseTotal .Greek v1_310 = 7523 := ⟨rfl, rfl⟩

/-- Acts 20:12 (Pym 45, 4286). -/
def v1_311 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Rho, .Iota, .Omega, .SigmaFinal]
  ]
theorem v1_311_pair : verseCount .Greek v1_311 = 45 ∧ verseTotal .Greek v1_311 = 4286 := ⟨rfl, rfl⟩

/-- Acts 20:13 (Pym 128, 11246). -/
def v1_312 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Zeta, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu]
  ]
theorem v1_312_pair : verseCount .Greek v1_312 = 128 ∧ verseTotal .Greek v1_312 = 11246 := ⟨rfl, rfl⟩

/-- Acts 20:14 (Pym 64, 5838). -/
def v1_313 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Sigma, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Tau, .Upsilon, .Lambda, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v1_313_pair : verseCount .Greek v1_313 = 64 ∧ verseTotal .Greek v1_313 = 5838 := ⟨rfl, rfl⟩

/-- Acts 20:15 (Pym 110, 9485). -/
def v1_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Rho, .Upsilon, .SigmaFinal],
    [.Chi, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Mu, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Lambda, .Eta, .Tau, .Omicron, .Nu]
  ]
theorem v1_314_pair : verseCount .Greek v1_314 = 110 ∧ verseTotal .Greek v1_314 = 9485 := ⟨rfl, rfl⟩

/-- Acts 20:16 (Pym 147, 15415). -/
def v1_315 : VerseOf .Greek := [
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Kappa, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Tau, .Rho, .Iota, .Beta, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_315_pair : verseCount .Greek v1_315 = 147 ∧ verseTotal .Greek v1_315 = 15415 := ⟨rfl, rfl⟩

/-- Acts 20:17 (Pym 70, 8408). -/
def v1_316 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Iota, .Lambda, .Eta, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_316_pair : verseCount .Greek v1_316 = 70 ∧ verseTotal .Greek v1_316 = 8408 := ⟨rfl, rfl⟩

/-- Acts 20:18 (Pym 117, 13744). -/
def v1_317 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu]
  ]
theorem v1_317_pair : verseCount .Greek v1_317 = 117 ∧ verseTotal .Greek v1_317 = 13744 := ⟨rfl, rfl⟩

/-- Acts 20:19 (Pym 103, 16773). -/
def v1_318 : VerseOf .Greek := [
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Omicron, .Upsilon, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_318_pair : verseCount .Greek v1_318 = 103 ∧ verseTotal .Greek v1_318 = 16773 := ⟨rfl, rfl⟩

/-- Acts 20:20 (Pym 85, 9972). -/
def v1_319 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Eta, .Mu, .Omicron, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_319_pair : verseCount .Greek v1_319 = 85 ∧ verseTotal .Greek v1_319 = 9972 := ⟨rfl, rfl⟩

/-- Acts 20:21 (Pym 86, 7671). -/
def v1_320 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_320_pair : verseCount .Greek v1_320 = 86 ∧ verseTotal .Greek v1_320 = 7671 := ⟨rfl, rfl⟩

/-- Acts 20:22 (Pym 84, 9929). -/
def v1_321 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal]
  ]
theorem v1_321_pair : verseCount .Greek v1_321 = 84 ∧ verseTotal .Greek v1_321 = 9929 := ⟨rfl, rfl⟩

/-- Acts 20:23 (Pym 80, 6605). -/
def v1_322 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Sigma, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_322_pair : verseCount .Greek v1_322 = 80 ∧ verseTotal .Greek v1_322 = 6605 := ⟨rfl, rfl⟩

/-- Acts 20:24 (Pym 150, 18440). -/
def v1_323 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Tau, .Iota, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Rho, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_323_pair : verseCount .Greek v1_323 = 150 ∧ verseTotal .Greek v1_323 = 18440 := ⟨rfl, rfl⟩

/-- Acts 20:25 (Pym 88, 10664). -/
def v1_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_324_pair : verseCount .Greek v1_324 = 88 ∧ verseTotal .Greek v1_324 = 10664 := ⟨rfl, rfl⟩

/-- Acts 20:26 (Pym 68, 6616). -/
def v1_325 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_325_pair : verseCount .Greek v1_325 = 68 ∧ verseTotal .Greek v1_325 = 6616 := ⟨rfl, rfl⟩

/-- Acts 20:27 (Pym 57, 5639). -/
def v1_326 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_326_pair : verseCount .Greek v1_326 = 57 ∧ verseTotal .Greek v1_326 = 5639 := ⟨rfl, rfl⟩

/-- Acts 20:28 (Pym 135, 15403). -/
def v1_327 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_327_pair : verseCount .Greek v1_327 = 135 ∧ verseTotal .Greek v1_327 = 15403 := ⟨rfl, rfl⟩

/-- Acts 20:29 (Pym 80, 8420). -/
def v1_328 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Iota, .Xi, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Kappa, .Omicron, .Iota],
    [.Beta, .Alpha, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_328_pair : verseCount .Greek v1_328 = 80 ∧ verseTotal .Greek v1_328 = 8420 := ⟨rfl, rfl⟩

/-- Acts 20:30 (Pym 85, 11827). -/
def v1_329 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_329_pair : verseCount .Greek v1_329 = 85 ∧ verseTotal .Greek v1_329 = 11827 := ⟨rfl, rfl⟩

/-- Acts 20:31 (Pym 92, 9520). -/
def v1_330 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Rho, .Iota, .Epsilon, .Tau, .Iota, .Alpha, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Omega, .Nu],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v1_330_pair : verseCount .Greek v1_330 = 92 ∧ verseTotal .Greek v1_330 = 9520 := ⟨rfl, rfl⟩

/-- Acts 20:32 (Pym 118, 14837). -/
def v1_331 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v1_331_pair : verseCount .Greek v1_331 = 118 ∧ verseTotal .Greek v1_331 = 14837 := ⟨rfl, rfl⟩

/-- Acts 20:33 (Pym 42, 5498). -/
def v1_332 : VerseOf .Greek := [
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Chi, .Rho, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha]
  ]
theorem v1_332_pair : verseCount .Greek v1_332 = 42 ∧ verseTotal .Greek v1_332 = 5498 := ⟨rfl, rfl⟩

/-- Acts 20:34 (Pym 72, 9447). -/
def v1_333 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_333_pair : verseCount .Greek v1_333 = 72 ∧ verseTotal .Greek v1_333 = 9447 := ⟨rfl, rfl⟩

/-- Acts 20:35 (Pym 150, 17511). -/
def v1_334 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v1_334_pair : verseCount .Greek v1_334 = 150 ∧ verseTotal .Greek v1_334 = 17511 := ⟨rfl, rfl⟩

/-- Acts 20:36 (Pym 54, 7360). -/
def v1_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron]
  ]
theorem v1_335_pair : verseCount .Greek v1_335 = 54 ∧ verseTotal .Greek v1_335 = 7360 := ⟨rfl, rfl⟩

/-- Acts 20:37 (Pym 81, 9517). -/
def v1_336 : VerseOf .Greek := [
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_336_pair : verseCount .Greek v1_336 = 81 ∧ verseTotal .Greek v1_336 = 9517 := ⟨rfl, rfl⟩

/-- Acts 20:38 (Pym 102, 13432). -/
def v1_337 : VerseOf .Greek := [
    [.Omicron, .Delta, .Upsilon, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Omega],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Pi, .Epsilon, .Mu, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu]
  ]
theorem v1_337_pair : verseCount .Greek v1_337 = 102 ∧ verseTotal .Greek v1_337 = 13432 := ⟨rfl, rfl⟩

/-- Acts 21:1 (Pym 110, 10927). -/
def v1_338 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Delta, .Rho, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega],
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Rho, .Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Alpha, .Rho, .Alpha]
  ]
theorem v1_338_pair : verseCount .Greek v1_338 = 110 ∧ verseTotal .Greek v1_338 = 10927 := ⟨rfl, rfl⟩

/-- Acts 21:2 (Pym 54, 4878). -/
def v1_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Pi, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v1_339_pair : verseCount .Greek v1_339 = 54 ∧ verseTotal .Greek v1_339 = 4878 := ⟨rfl, rfl⟩

/-- Acts 21:3 (Pym 130, 12041). -/
def v1_340 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Phi, .Alpha, .Nu, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Upsilon, .Pi, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Lambda, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Sigma, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Gamma, .Omicron, .Mu, .Omicron, .Nu]
  ]
theorem v1_340_pair : verseCount .Greek v1_340 = 130 ∧ verseTotal .Greek v1_340 = 12041 := ⟨rfl, rfl⟩

/-- Acts 21:4 (Pym 109, 11483). -/
def v1_341 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_341_pair : verseCount .Greek v1_341 = 109 ∧ verseTotal .Greek v1_341 = 11483 := ⟨rfl, rfl⟩

/-- Acts 21:5 (Pym 156, 15927). -/
def v1_342 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Xi, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Pi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v1_342_pair : verseCount .Greek v1_342 = 156 ∧ verseTotal .Greek v1_342 = 15927 := ⟨rfl, rfl⟩

/-- Acts 21:6 (Pym 70, 5047). -/
def v1_343 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha]
  ]
theorem v1_343_pair : verseCount .Greek v1_343 = 70 ∧ verseTotal .Greek v1_343 = 5047 := ⟨rfl, rfl⟩

/-- Acts 21:7 (Pym 113, 10245). -/
def v1_344 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omicron, .Lambda, .Epsilon, .Mu, .Alpha, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_344_pair : verseCount .Greek v1_344 = 113 ∧ verseTotal .Greek v1_344 = 10245 := ⟨rfl, rfl⟩

/-- Acts 21:8 (Pym 120, 11878). -/
def v1_345 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_345_pair : verseCount .Greek v1_345 = 120 ∧ verseTotal .Greek v1_345 = 11878 := ⟨rfl, rfl⟩

/-- Acts 21:9 (Pym 49, 6641). -/
def v1_346 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v1_346_pair : verseCount .Greek v1_346 = 49 ∧ verseTotal .Greek v1_346 = 6641 := ⟨rfl, rfl⟩

/-- Acts 21:10 (Pym 72, 6990). -/
def v1_347 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Beta, .Omicron, .SigmaFinal]
  ]
theorem v1_347_pair : verseCount .Greek v1_347 = 72 ∧ verseTotal .Greek v1_347 = 6990 := ⟨rfl, rfl⟩

/-- Acts 21:11 (Pym 189, 22777). -/
def v1_348 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Alpha, .Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Zeta, .Omega, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v1_348_pair : verseCount .Greek v1_348 = 189 ∧ verseTotal .Greek v1_348 = 22777 := ⟨rfl, rfl⟩

/-- Acts 21:12 (Pym 83, 7779). -/
def v1_349 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu, .Tau, .Omicron, .Pi, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_349_pair : verseCount .Greek v1_349 = 83 ∧ verseTotal .Greek v1_349 = 7779 := ⟨rfl, rfl⟩

/-- Acts 21:13 (Pym 154, 17125). -/
def v1_350 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Theta, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_350_pair : verseCount .Greek v1_350 = 154 ∧ verseTotal .Greek v1_350 = 17125 := ⟨rfl, rfl⟩

/-- Acts 21:14 (Pym 61, 7502). -/
def v1_351 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v1_351_pair : verseCount .Greek v1_351 = 61 ∧ verseTotal .Greek v1_351 = 7502 := ⟨rfl, rfl⟩

/-- Acts 21:15 (Pym 60, 4934). -/
def v1_352 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_352_pair : verseCount .Greek v1_352 = 60 ∧ verseTotal .Greek v1_352 = 4934 := ⟨rfl, rfl⟩

/-- Acts 21:16 (Pym 93, 12320). -/
def v1_353 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Omega],
    [.Xi, .Epsilon, .Nu, .Iota, .Sigma, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Mu, .Nu, .Alpha, .Sigma, .Omega, .Nu, .Iota],
    [.Tau, .Iota, .Nu, .Iota],
    [.Kappa, .Upsilon, .Pi, .Rho, .Iota, .Omega],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .Omega],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta]
  ]
theorem v1_353_pair : verseCount .Greek v1_353 = 93 ∧ verseTotal .Greek v1_353 = 12320 := ⟨rfl, rfl⟩

/-- Acts 21:17 (Pym 58, 5942). -/
def v1_354 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota]
  ]
theorem v1_354_pair : verseCount .Greek v1_354 = 58 ∧ verseTotal .Greek v1_354 = 5942 := ⟨rfl, rfl⟩

/-- Acts 21:18 (Pym 74, 7367). -/
def v1_355 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Iota, .Sigma, .Eta, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota]
  ]
theorem v1_355_pair : verseCount .Greek v1_355 = 74 ∧ verseTotal .Greek v1_355 = 7367 := ⟨rfl, rfl⟩

/-- Acts 21:19 (Pym 88, 8098). -/
def v1_356 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Gamma, .Epsilon, .Iota, .Tau, .Omicron],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_356_pair : verseCount .Greek v1_356 = 88 ∧ verseTotal .Greek v1_356 = 8098 := ⟨rfl, rfl⟩

/-- Acts 21:20 (Pym 136, 17262). -/
def v1_357 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon],
    [.Pi, .Omicron, .Sigma, .Alpha, .Iota],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_357_pair : verseCount .Greek v1_357 = 136 ∧ verseTotal .Greek v1_357 = 17262 := ⟨rfl, rfl⟩

/-- Acts 21:21 (Pym 136, 15080). -/
def v1_358 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu]
  ]
theorem v1_358_pair : verseCount .Greek v1_358 = 136 ∧ verseTotal .Greek v1_358 = 15080 := ⟨rfl, rfl⟩

/-- Acts 21:22 (Pym 37, 5011). -/
def v1_359 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .SigmaFinal]
  ]
theorem v1_359_pair : verseCount .Greek v1_359 = 37 ∧ verseTotal .Greek v1_359 = 5011 := ⟨rfl, rfl⟩

/-- Acts 21:23 (Pym 69, 8805). -/
def v1_360 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Omicron],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_360_pair : verseCount .Greek v1_360 = 69 ∧ verseTotal .Greek v1_360 = 8805 := ⟨rfl, rfl⟩

/-- Acts 21:24 (Pym 163, 20798). -/
def v1_361 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Gamma, .Nu, .Iota, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Xi, .Upsilon, .Rho, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Eta, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Tau, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu]
  ]
theorem v1_361_pair : verseCount .Greek v1_361 = 163 ∧ verseTotal .Greek v1_361 = 20798 := ⟨rfl, rfl⟩

/-- Acts 21:25 (Pym 113, 12755). -/
def v1_362 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Iota, .Kappa, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v1_362_pair : verseCount .Greek v1_362 = 113 ∧ verseTotal .Greek v1_362 = 12755 := ⟨rfl, rfl⟩

/-- Acts 21:26 (Pym 165, 21819). -/
def v1_363 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Nu, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha]
  ]
theorem v1_363_pair : verseCount .Greek v1_363 = 165 ∧ verseTotal .Greek v1_363 = 21819 := ⟨rfl, rfl⟩

/-- Acts 21:27 (Pym 127, 13677). -/
def v1_364 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Iota],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Epsilon, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v1_364_pair : verseCount .Greek v1_364 = 127 ∧ verseTotal .Greek v1_364 = 13677 := ⟨rfl, rfl⟩

/-- Acts 21:28 (Pym 179, 19768). -/
def v1_365 : VerseOf .Greek := [
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Beta, .Omicron, .Eta, .Theta, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_365_pair : verseCount .Greek v1_365 = 179 ∧ verseTotal .Greek v1_365 = 19768 := ⟨rfl, rfl⟩

/-- Acts 21:29 (Pym 92, 9981). -/
def v1_366 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Rho, .Omicron, .Phi, .Iota, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Zeta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_366_pair : verseCount .Greek v1_366 = 92 ∧ verseTotal .Greek v1_366 = 9981 := ⟨rfl, rfl⟩

/-- Acts 21:30 (Pym 116, 11433). -/
def v1_367 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Iota, .Nu, .Eta, .Theta, .Eta],
    [.Tau, .Epsilon],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Delta, .Rho, .Omicron, .Mu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Lambda, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Theta, .Upsilon, .Rho, .Alpha, .Iota]
  ]
theorem v1_367_pair : verseCount .Greek v1_367 = 116 ∧ verseTotal .Greek v1_367 = 11433 := ⟨rfl, rfl⟩

/-- Acts 21:31 (Pym 83, 12368). -/
def v1_368 : VerseOf .Greek := [
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Phi, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Lambda, .Eta],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Upsilon, .Nu, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_368_pair : verseCount .Greek v1_368 = 83 ∧ verseTotal .Greek v1_368 = 12368 := ⟨rfl, rfl⟩

/-- Acts 21:32 (Pym 128, 17877). -/
def v1_369 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Delta, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v1_369_pair : verseCount .Greek v1_369 = 128 ∧ verseTotal .Greek v1_369 = 17877 := ⟨rfl, rfl⟩

/-- Acts 21:33 (Pym 102, 10418). -/
def v1_370 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon],
    [.Delta, .Epsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Sigma, .Iota],
    [.Delta, .Upsilon, .Sigma, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v1_370_pair : verseCount .Greek v1_370 = 102 ∧ verseTotal .Greek v1_370 = 10418 := ⟨rfl, rfl⟩

/-- Acts 21:34 (Pym 113, 13540). -/
def v1_371 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v1_371_pair : verseCount .Greek v1_371 = 113 ∧ verseTotal .Greek v1_371 = 13540 := ⟨rfl, rfl⟩

/-- Acts 21:35 (Pym 85, 11820). -/
def v1_372 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Theta, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Eta],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Beta, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_372_pair : verseCount .Greek v1_372 = 85 ∧ verseTotal .Greek v1_372 = 11820 := ⟨rfl, rfl⟩

/-- Acts 21:36 (Pym 45, 4454). -/
def v1_373 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_373_pair : verseCount .Greek v1_373 = 45 ∧ verseTotal .Greek v1_373 = 4454 := ⟨rfl, rfl⟩

/-- Acts 21:37 (Pym 106, 11241). -/
def v1_374 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omega],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Sigma, .Tau, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_374_pair : verseCount .Greek v1_374 = 106 ∧ verseTotal .Greek v1_374 = 11241 := ⟨rfl, rfl⟩

/-- Acts 21:38 (Pym 109, 16521). -/
def v1_375 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Rho, .Alpha],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Iota, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Nu]
  ]
theorem v1_375_pair : verseCount .Greek v1_375 = 109 ∧ verseTotal .Greek v1_375 = 16521 := ⟨rfl, rfl⟩

/-- Acts 21:39 (Pym 121, 12710). -/
def v1_376 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Rho, .Sigma, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Sigma, .Eta, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v1_376_pair : verseCount .Greek v1_376 = 121 ∧ verseTotal .Greek v1_376 = 12710 := ⟨rfl, rfl⟩

/-- Acts 21:40 (Pym 123, 17111). -/
def v1_377 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Theta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Epsilon, .Iota, .Sigma, .Epsilon],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Gamma, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Delta, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v1_377_pair : verseCount .Greek v1_377 = 123 ∧ verseTotal .Greek v1_377 = 17111 := ⟨rfl, rfl⟩

/-- Acts 22:1 (Pym 58, 5783). -/
def v1_378 : VerseOf .Greek := [
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_378_pair : verseCount .Greek v1_378 = 58 ∧ verseTotal .Greek v1_378 = 5783 := ⟨rfl, rfl⟩

/-- Acts 22:2 (Pym 77, 9442). -/
def v1_379 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Delta, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v1_379_pair : verseCount .Greek v1_379 = 77 ∧ verseTotal .Greek v1_379 = 9442 := ⟨rfl, rfl⟩

/-- Acts 22:3 (Pym 189, 21193). -/
def v1_380 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Rho, .Sigma, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Theta, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Alpha, .Lambda, .Iota, .Eta, .Lambda],
    [.Pi, .Epsilon, .Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omega, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v1_380_pair : verseCount .Greek v1_380 = 189 ∧ verseTotal .Greek v1_380 = 21193 := ⟨rfl, rfl⟩

/-- Acts 22:4 (Pym 82, 9452). -/
def v1_381 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Alpha],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Sigma, .Mu, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal]
  ]
theorem v1_381_pair : verseCount .Greek v1_381 = 82 ∧ verseTotal .Greek v1_381 = 9452 := ⟨rfl, rfl⟩

/-- Acts 22:5 (Pym 168, 18932). -/
def v1_382 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Eta, .Nu],
    [.Alpha, .Xi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Sigma, .Epsilon],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .Mu, .Omega, .Rho, .Eta, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_382_pair : verseCount .Greek v1_382 = 168 ∧ verseTotal .Greek v1_382 = 18932 := ⟨rfl, rfl⟩

/-- Acts 22:6 (Pym 105, 10875). -/
def v1_383 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Eta],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Mu, .Epsilon, .Sigma, .Eta, .Mu, .Beta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Xi, .Alpha, .Iota, .Phi, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Sigma, .Tau, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Phi, .Omega, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v1_383_pair : verseCount .Greek v1_383 = 105 ∧ verseTotal .Greek v1_383 = 10875 := ⟨rfl, rfl⟩

/-- Acts 22:7 (Pym 64, 8091). -/
def v1_384 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Delta, .Alpha, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_384_pair : verseCount .Greek v1_384 = 64 ∧ verseTotal .Greek v1_384 = 8091 := ⟨rfl, rfl⟩

/-- Acts 22:8 (Pym 72, 7954). -/
def v1_385 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_385_pair : verseCount .Greek v1_385 = 72 ∧ verseTotal .Greek v1_385 = 7954 := ⟨rfl, rfl⟩

/-- Acts 22:9 (Pym 68, 9150). -/
def v1_386 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_386_pair : verseCount .Greek v1_386 = 68 ∧ verseTotal .Greek v1_386 = 9150 := ⟨rfl, rfl⟩

/-- Acts 22:10 (Pym 114, 11100). -/
def v1_387 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Tau, .Epsilon, .Tau, .Alpha, .Kappa, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v1_387_pair : verseCount .Greek v1_387 = 114 ∧ verseTotal .Greek v1_387 = 11100 := ⟨rfl, rfl⟩

/-- Acts 22:11 (Pym 90, 12862). -/
def v1_388 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu]
  ]
theorem v1_388_pair : verseCount .Greek v1_388 = 90 ∧ verseTotal .Greek v1_388 = 12862 := ⟨rfl, rfl⟩

/-- Acts 22:12 (Pym 80, 10852). -/
def v1_389 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_389_pair : verseCount .Greek v1_389 = 80 ∧ verseTotal .Greek v1_389 = 10852 := ⟨rfl, rfl⟩

/-- Acts 22:13 (Pym 79, 9218). -/
def v1_390 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_390_pair : verseCount .Greek v1_390 = 79 ∧ verseTotal .Greek v1_390 = 9218 := ⟨rfl, rfl⟩

/-- Acts 22:14 (Pym 112, 14254). -/
def v1_391 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Sigma, .Epsilon],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_391_pair : verseCount .Greek v1_391 = 112 ∧ verseTotal .Greek v1_391 = 14254 := ⟨rfl, rfl⟩

/-- Acts 22:15 (Pym 54, 8834). -/
def v1_392 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v1_392_pair : verseCount .Greek v1_392 = 54 ∧ verseTotal .Greek v1_392 = 8834 := ⟨rfl, rfl⟩

/-- Acts 22:16 (Pym 82, 7724). -/
def v1_393 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_393_pair : verseCount .Greek v1_393 = 82 ∧ verseTotal .Greek v1_393 = 7724 := ⟨rfl, rfl⟩

/-- Acts 22:17 (Pym 84, 9687). -/
def v1_394 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_394_pair : verseCount .Greek v1_394 = 84 ∧ verseTotal .Greek v1_394 = 9687 := ⟨rfl, rfl⟩

/-- Acts 22:18 (Pym 97, 8488). -/
def v1_395 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Pi, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Xi],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Xi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_395_pair : verseCount .Greek v1_395 = 97 ∧ verseTotal .Greek v1_395 = 8488 := ⟨rfl, rfl⟩

/-- Acts 22:19 (Pym 92, 12781). -/
def v1_396 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Eta, .Mu, .Eta, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Iota, .Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v1_396_pair : verseCount .Greek v1_396 = 92 ∧ verseTotal .Greek v1_396 = 12781 := ⟨rfl, rfl⟩

/-- Acts 22:20 (Pym 114, 18376). -/
def v1_397 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Upsilon, .Nu, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Eta, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_397_pair : verseCount .Greek v1_397 = 114 ∧ verseTotal .Greek v1_397 = 18376 := ⟨rfl, rfl⟩

/-- Acts 22:21 (Pym 52, 5244). -/
def v1_398 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Epsilon, .Xi, .Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Omega],
    [.Sigma, .Epsilon]
  ]
theorem v1_398_pair : verseCount .Greek v1_398 = 52 ∧ verseTotal .Greek v1_398 = 5244 := ⟨rfl, rfl⟩

/-- Acts 22:22 (Pym 105, 13896). -/
def v1_399 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Eta, .Nu]
  ]
theorem v1_399_pair : verseCount .Greek v1_399 = 105 ∧ verseTotal .Greek v1_399 = 13896 := ⟨rfl, rfl⟩
