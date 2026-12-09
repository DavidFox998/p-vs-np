/-!
# The Tapestry — NT 03-Lk, part 1 of 3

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


/-- Luke 1:1 (Pym 83, 7457). -/
def v0_0 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta, .Pi, .Epsilon, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Chi, .Epsilon, .Iota, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Gamma, .Eta, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 83 ∧ verseTotal .Greek v0_0 = 7457 := ⟨rfl, rfl⟩

/-- Luke 1:2 (Pym 63, 6462). -/
def v0_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Pi, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 63 ∧ verseTotal .Greek v0_1 = 6462 := ⟨rfl, rfl⟩

/-- Luke 1:3 (Pym 74, 6833). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Omicron, .Xi, .Epsilon],
    [.Kappa, .Alpha, .Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Kappa, .Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .Phi, .Iota, .Lambda, .Epsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 74 ∧ verseTotal .Greek v0_2 = 6833 := ⟨rfl, rfl⟩

/-- Luke 1:4 (Pym 42, 5517). -/
def v0_3 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 42 ∧ verseTotal .Greek v0_3 = 5517 := ⟨rfl, rfl⟩

/-- Luke 1:5 (Pym 137, 16723). -/
def v0_4 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Phi, .Eta, .Mu, .Epsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Beta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Alpha, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 137 ∧ verseTotal .Greek v0_4 = 16723 := ⟨rfl, rfl⟩

/-- Luke 1:6 (Pym 99, 9396). -/
def v0_5 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .Iota]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 99 ∧ verseTotal .Greek v0_5 = 9396 := ⟨rfl, rfl⟩

/-- Luke 1:7 (Pym 89, 8429). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omicron, .Tau, .Iota],
    [.Eta, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Sigma, .Tau, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 89 ∧ verseTotal .Greek v0_6 = 8429 := ⟨rfl, rfl⟩

/-- Luke 1:8 (Pym 67, 8266). -/
def v0_7 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Tau, .Alpha, .Xi, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Phi, .Eta, .Mu, .Epsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 67 ∧ verseTotal .Greek v0_7 = 8266 := ⟨rfl, rfl⟩

/-- Luke 1:9 (Pym 65, 7883). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 65 ∧ verseTotal .Greek v0_8 = 7883 := ⟨rfl, rfl⟩

/-- Luke 1:10 (Pym 57, 7913). -/
def v0_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 57 ∧ verseTotal .Greek v0_9 = 7913 := ⟨rfl, rfl⟩

/-- Luke 1:11 (Pym 64, 10917). -/
def v0_10 : VerseOf .Greek := [
    [.Omega, .Phi, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Mu, .Iota, .Alpha, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 64 ∧ verseTotal .Greek v0_10 = 10917 := ⟨rfl, rfl⟩

/-- Luke 1:12 (Pym 46, 5048). -/
def v0_11 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 46 ∧ verseTotal .Greek v0_11 = 5048 := ⟨rfl, rfl⟩

/-- Luke 1:13 (Pym 127, 12158). -/
def v0_12 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Eta],
    [.Delta, .Epsilon, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 127 ∧ verseTotal .Greek v0_12 = 12158 := ⟨rfl, rfl⟩

/-- Luke 1:14 (Pym 64, 5559). -/
def v0_13 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 64 ∧ verseTotal .Greek v0_13 = 5559 := ⟨rfl, rfl⟩

/-- Luke 1:15 (Pym 104, 10050). -/
def v0_14 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Kappa, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 104 ∧ verseTotal .Greek v0_14 = 10050 := ⟨rfl, rfl⟩

/-- Luke 1:16 (Pym 54, 7935). -/
def v0_15 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 54 ∧ verseTotal .Greek v0_15 = 7935 := ⟨rfl, rfl⟩

/-- Luke 1:17 (Pym 150, 15727). -/
def v0_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 150 ∧ verseTotal .Greek v0_16 = 15727 := ⟨rfl, rfl⟩

/-- Luke 1:18 (Pym 108, 10898). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Upsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 108 ∧ verseTotal .Greek v0_17 = 10898 := ⟨rfl, rfl⟩

/-- Luke 1:19 (Pym 119, 11531). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Gamma, .Alpha, .Beta, .Rho, .Iota, .Eta, .Lambda],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 119 ∧ verseTotal .Greek v0_18 = 11531 := ⟨rfl, rfl⟩

/-- Luke 1:20 (Pym 129, 15521). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Eta],
    [.Sigma, .Iota, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 129 ∧ verseTotal .Greek v0_19 = 15521 := ⟨rfl, rfl⟩

/-- Luke 1:21 (Pym 67, 8542). -/
def v0_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Omicron, .Nu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 67 ∧ verseTotal .Greek v0_20 = 8542 := ⟨rfl, rfl⟩

/-- Luke 1:22 (Pym 109, 14004). -/
def v0_21 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Pi, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Mu, .Epsilon, .Nu, .Epsilon, .Nu],
    [.Kappa, .Omega, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 109 ∧ verseTotal .Greek v0_21 = 14004 := ⟨rfl, rfl⟩

/-- Luke 1:23 (Pym 72, 7252). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Tau, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 72 ∧ verseTotal .Greek v0_22 = 7252 := ⟨rfl, rfl⟩

/-- Luke 1:24 (Pym 85, 8368). -/
def v0_23 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Kappa, .Rho, .Upsilon, .Beta, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 85 ∧ verseTotal .Greek v0_23 = 8368 := ⟨rfl, rfl⟩

/-- Luke 1:25 (Pym 73, 7082). -/
def v0_24 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 73 ∧ verseTotal .Greek v0_24 = 7082 := ⟨rfl, rfl⟩

/-- Luke 1:26 (Pym 82, 7724). -/
def v0_25 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Mu, .Eta, .Nu, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Tau, .Omega],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Beta, .Rho, .Iota, .Eta, .Lambda],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 82 ∧ verseTotal .Greek v0_25 = 7724 := ⟨rfl, rfl⟩

/-- Luke 1:27 (Pym 80, 7791). -/
def v0_26 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Epsilon, .Xi],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 80 ∧ verseTotal .Greek v0_26 = 7791 := ⟨rfl, rfl⟩

/-- Luke 1:28 (Pym 56, 7040). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon],
    [.Kappa, .Epsilon, .Chi, .Alpha, .Rho, .Iota, .Tau, .Omega, .Mu, .Epsilon, .Nu, .Eta],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 56 ∧ verseTotal .Greek v0_27 = 7040 := ⟨rfl, rfl⟩

/-- Luke 1:29 (Pym 60, 6424). -/
def v0_28 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Eta],
    [.Omicron],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 60 ∧ verseTotal .Greek v0_28 = 6424 := ⟨rfl, rfl⟩

/-- Luke 1:30 (Pym 55, 6225). -/
def v0_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 55 ∧ verseTotal .Greek v0_29 = 6225 := ⟨rfl, rfl⟩

/-- Luke 1:31 (Pym 63, 6546). -/
def v0_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Eta, .Mu, .Psi, .Eta],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Xi, .Eta],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 63 ∧ verseTotal .Greek v0_30 = 6546 := ⟨rfl, rfl⟩

/-- Luke 1:32 (Pym 90, 12772). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 90 ∧ verseTotal .Greek v0_31 = 12772 := ⟨rfl, rfl⟩

/-- Luke 1:33 (Pym 75, 8489). -/
def v0_32 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 75 ∧ verseTotal .Greek v0_32 = 8489 := ⟨rfl, rfl⟩

/-- Luke 1:34 (Pym 58, 6728). -/
def v0_33 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 58 ∧ verseTotal .Greek v0_33 = 6728 := ⟨rfl, rfl⟩

/-- Luke 1:35 (Pym 128, 10962). -/
def v0_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Iota, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 128 ∧ verseTotal .Greek v0_34 = 10962 := ⟨rfl, rfl⟩

/-- Luke 1:36 (Pym 102, 10821). -/
def v0_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Eta],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Lambda, .Eta, .Phi, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Gamma, .Eta, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Sigma, .Tau, .Epsilon, .Iota, .Rho, .Alpha]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 102 ∧ verseTotal .Greek v0_35 = 10821 := ⟨rfl, rfl⟩

/-- Luke 1:37 (Pym 34, 3565). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu],
    [.Rho, .Eta, .Mu, .Alpha]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 34 ∧ verseTotal .Greek v0_36 = 3565 := ⟨rfl, rfl⟩

/-- Luke 1:38 (Pym 77, 6080). -/
def v0_37 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 77 ∧ verseTotal .Greek v0_37 = 6080 := ⟨rfl, rfl⟩

/-- Luke 1:39 (Pym 81, 6888). -/
def v0_38 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Rho, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 81 ∧ verseTotal .Greek v0_38 = 6888 := ⟨rfl, rfl⟩

/-- Luke 1:40 (Pym 52, 4194). -/
def v0_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 52 ∧ verseTotal .Greek v0_39 = 4194 := ⟨rfl, rfl⟩

/-- Luke 1:41 (Pym 114, 10825). -/
def v0_40 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Epsilon, .Sigma, .Kappa, .Iota, .Rho, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Beta, .Rho, .Epsilon, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 114 ∧ verseTotal .Greek v0_40 = 10825 := ⟨rfl, rfl⟩

/-- Luke 1:42 (Pym 89, 7330). -/
def v0_41 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Eta],
    [.Sigma, .Upsilon],
    [.Epsilon, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Xi, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 89 ∧ verseTotal .Greek v0_41 = 7330 := ⟨rfl, rfl⟩

/-- Luke 1:43 (Pym 48, 4862). -/
def v0_42 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 48 ∧ verseTotal .Greek v0_42 = 4862 := ⟨rfl, rfl⟩

/-- Luke 1:44 (Pym 89, 11456). -/
def v0_43 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Kappa, .Iota, .Rho, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Rho, .Epsilon, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 89 ∧ verseTotal .Greek v0_43 = 11456 := ⟨rfl, rfl⟩

/-- Luke 1:45 (Pym 68, 7015). -/
def v0_44 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 68 ∧ verseTotal .Greek v0_44 = 7015 := ⟨rfl, rfl⟩

/-- Luke 1:46 (Pym 40, 4213). -/
def v0_45 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 40 ∧ verseTotal .Greek v0_45 = 4213 := ⟨rfl, rfl⟩

/-- Luke 1:47 (Pym 43, 6862). -/
def v0_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 43 ∧ verseTotal .Greek v0_46 = 6862 := ⟨rfl, rfl⟩

/-- Luke 1:48 (Pym 84, 8945). -/
def v0_47 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 84 ∧ verseTotal .Greek v0_47 = 8945 := ⟨rfl, rfl⟩

/-- Luke 1:49 (Pym 48, 4040). -/
def v0_48 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 48 ∧ verseTotal .Greek v0_48 = 4040 := ⟨rfl, rfl⟩

/-- Luke 1:50 (Pym 53, 5474). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 53 ∧ verseTotal .Greek v0_49 = 5474 := ⟨rfl, rfl⟩

/-- Luke 1:51 (Pym 71, 7789). -/
def v0_50 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Beta, .Rho, .Alpha, .Chi, .Iota, .Omicron, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 71 ∧ verseTotal .Greek v0_50 = 7789 := ⟨rfl, rfl⟩

/-- Luke 1:52 (Pym 43, 5818). -/
def v0_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 43 ∧ verseTotal .Greek v0_51 = 5818 := ⟨rfl, rfl⟩

/-- Luke 1:53 (Pym 56, 6221). -/
def v0_52 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 56 ∧ verseTotal .Greek v0_52 = 6221 := ⟨rfl, rfl⟩

/-- Luke 1:54 (Pym 42, 3735). -/
def v0_53 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omicron],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Pi, .Alpha, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 42 ∧ verseTotal .Greek v0_53 = 3735 := ⟨rfl, rfl⟩

/-- Luke 1:55 (Pym 69, 10144). -/
def v0_54 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 69 ∧ verseTotal .Greek v0_54 = 10144 := ⟨rfl, rfl⟩

/-- Luke 1:56 (Pym 63, 7279). -/
def v0_55 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 63 ∧ verseTotal .Greek v0_55 = 7279 := ⟨rfl, rfl⟩

/-- Luke 1:57 (Pym 56, 5226). -/
def v0_56 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Beta, .Epsilon, .Tau],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 56 ∧ verseTotal .Greek v0_56 = 5226 := ⟨rfl, rfl⟩

/-- Luke 1:58 (Pym 96, 10231). -/
def v0_57 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Omicron, .Iota, .Kappa, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 96 ∧ verseTotal .Greek v0_57 = 10231 := ⟨rfl, rfl⟩

/-- Luke 1:59 (Pym 98, 9392). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Omicron, .Gamma, .Delta, .Omicron, .Eta],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 98 ∧ verseTotal .Greek v0_58 = 9392 := ⟨rfl, rfl⟩

/-- Luke 1:60 (Pym 55, 5174). -/
def v0_59 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 55 ∧ verseTotal .Greek v0_59 = 5174 := ⟨rfl, rfl⟩

/-- Luke 1:61 (Pym 73, 9258). -/
def v0_60 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 73 ∧ verseTotal .Greek v0_60 = 9258 := ⟨rfl, rfl⟩

/-- Luke 1:62 (Pym 46, 5318). -/
def v0_61 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 46 ∧ verseTotal .Greek v0_61 = 5318 := ⟨rfl, rfl⟩

/-- Luke 1:63 (Pym 72, 7268). -/
def v0_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 72 ∧ verseTotal .Greek v0_62 = 7268 := ⟨rfl, rfl⟩

/-- Luke 1:64 (Pym 68, 9033). -/
def v0_63 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 68 ∧ verseTotal .Greek v0_63 = 9033 := ⟨rfl, rfl⟩

/-- Luke 1:65 (Pym 102, 10294). -/
def v0_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Omicron, .Rho, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 102 ∧ verseTotal .Greek v0_64 = 10294 := ⟨rfl, rfl⟩

/-- Luke 1:66 (Pym 100, 11233). -/
def v0_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 100 ∧ verseTotal .Greek v0_65 = 11233 := ⟨rfl, rfl⟩

/-- Luke 1:67 (Pym 63, 7293). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 63 ∧ verseTotal .Greek v0_66 = 7293 := ⟨rfl, rfl⟩

/-- Luke 1:68 (Pym 71, 10576). -/
def v0_67 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 71 ∧ verseTotal .Greek v0_67 = 10576 := ⟨rfl, rfl⟩

/-- Luke 1:69 (Pym 49, 5175). -/
def v0_68 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Pi, .Alpha, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 49 ∧ verseTotal .Greek v0_68 = 5175 := ⟨rfl, rfl⟩

/-- Luke 1:70 (Pym 53, 8860). -/
def v0_69 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 53 ∧ verseTotal .Greek v0_69 = 8860 := ⟨rfl, rfl⟩

/-- Luke 1:71 (Pym 53, 9637). -/
def v0_70 : VerseOf .Greek := [
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Chi, .Theta, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 53 ∧ verseTotal .Greek v0_70 = 9637 := ⟨rfl, rfl⟩

/-- Luke 1:72 (Pym 60, 6472). -/
def v0_71 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 60 ∧ verseTotal .Greek v0_71 = 6472 := ⟨rfl, rfl⟩

/-- Luke 1:73 (Pym 49, 5408). -/
def v0_72 : VerseOf .Greek := [
    [.Omicron, .Rho, .Kappa, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Omega, .Mu, .Omicron, .Sigma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 49 ∧ verseTotal .Greek v0_72 = 5408 := ⟨rfl, rfl⟩

/-- Luke 1:74 (Pym 42, 7814). -/
def v0_73 : VerseOf .Greek := [
    [.Alpha, .Phi, .Omicron, .Beta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omega, .Nu],
    [.Rho, .Upsilon, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 42 ∧ verseTotal .Greek v0_73 = 7814 := ⟨rfl, rfl⟩

/-- Luke 1:75 (Pym 56, 6328). -/
def v0_74 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Sigma, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 56 ∧ verseTotal .Greek v0_74 = 6328 := ⟨rfl, rfl⟩

/-- Luke 1:76 (Pym 81, 10328). -/
def v0_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Eta],
    [.Pi, .Rho, .Omicron, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 81 ∧ verseTotal .Greek v0_75 = 10328 := ⟨rfl, rfl⟩

/-- Luke 1:77 (Pym 54, 10768). -/
def v0_76 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 54 ∧ verseTotal .Greek v0_76 = 10768 := ⟨rfl, rfl⟩

/-- Luke 1:78 (Pym 59, 7287). -/
def v0_77 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Tau, .Omicron, .Lambda, .Eta],
    [.Epsilon, .Xi],
    [.Upsilon, .Psi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 59 ∧ verseTotal .Greek v0_77 = 7287 := ⟨rfl, rfl⟩

/-- Luke 1:79 (Pym 84, 8382). -/
def v0_78 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Iota, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 84 ∧ verseTotal .Greek v0_78 = 8382 := ⟨rfl, rfl⟩

/-- Luke 1:80 (Pym 94, 9295). -/
def v0_79 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 94 ∧ verseTotal .Greek v0_79 = 9295 := ⟨rfl, rfl⟩

/-- Luke 2:1 (Pym 93, 6984). -/
def v0_80 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 93 ∧ verseTotal .Greek v0_80 = 6984 := ⟨rfl, rfl⟩

/-- Luke 2:2 (Pym 54, 6946). -/
def v0_81 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Eta, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 54 ∧ verseTotal .Greek v0_81 = 6946 := ⟨rfl, rfl⟩

/-- Luke 2:3 (Pym 55, 5582). -/
def v0_82 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 55 ∧ verseTotal .Greek v0_82 = 5582 := ⟨rfl, rfl⟩

/-- Luke 2:4 (Pym 128, 9998). -/
def v0_83 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 128 ∧ verseTotal .Greek v0_83 = 9998 := ⟨rfl, rfl⟩

/-- Luke 2:5 (Pym 48, 6844). -/
def v0_84 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Gamma, .Rho, .Alpha, .Psi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Upsilon, .Omega]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 48 ∧ verseTotal .Greek v0_84 = 6844 := ⟨rfl, rfl⟩

/-- Luke 2:6 (Pym 60, 5774). -/
def v0_85 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 60 ∧ verseTotal .Greek v0_85 = 5774 := ⟨rfl, rfl⟩

/-- Luke 2:7 (Pym 113, 13790). -/
def v0_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Tau, .Omicron, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Gamma, .Alpha, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Lambda, .Iota, .Nu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Alpha, .Tau, .Nu, .Eta],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 113 ∧ verseTotal .Greek v0_86 = 13790 := ⟨rfl, rfl⟩

/-- Luke 2:8 (Pym 89, 12190). -/
def v0_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Omega, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Gamma, .Rho, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 89 ∧ verseTotal .Greek v0_87 = 12190 := ⟨rfl, rfl⟩

/-- Luke 2:9 (Pym 81, 8160). -/
def v0_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Lambda, .Alpha, .Mu, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 81 ∧ verseTotal .Greek v0_88 = 8160 := ⟨rfl, rfl⟩

/-- Luke 2:10 (Pym 87, 8361). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 87 ∧ verseTotal .Greek v0_89 = 8361 := ⟨rfl, rfl⟩

/-- Luke 2:11 (Pym 57, 7472). -/
def v0_90 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Chi, .Theta, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 57 ∧ verseTotal .Greek v0_90 = 7472 := ⟨rfl, rfl⟩

/-- Luke 2:12 (Pym 67, 6974). -/
def v0_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Beta, .Rho, .Epsilon, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Gamma, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Alpha, .Tau, .Nu, .Eta]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 67 ∧ verseTotal .Greek v0_91 = 6974 := ⟨rfl, rfl⟩

/-- Luke 2:13 (Pym 78, 10129). -/
def v0_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Iota, .Phi, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 78 ∧ verseTotal .Greek v0_92 = 10129 := ⟨rfl, rfl⟩

/-- Luke 2:14 (Pym 51, 5497). -/
def v0_93 : VerseOf .Greek := [
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 51 ∧ verseTotal .Greek v0_93 = 5497 := ⟨rfl, rfl⟩

/-- Luke 2:15 (Pym 148, 14982). -/
def v0_94 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Lambda, .Epsilon, .Epsilon, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 148 ∧ verseTotal .Greek v0_94 = 14982 := ⟨rfl, rfl⟩

/-- Luke 2:16 (Pym 78, 7782). -/
def v0_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Sigma, .Pi, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Rho, .Epsilon, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Alpha, .Tau, .Nu, .Eta]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 78 ∧ verseTotal .Greek v0_95 = 7782 := ⟨rfl, rfl⟩

/-- Luke 2:17 (Pym 71, 9085). -/
def v0_96 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 71 ∧ verseTotal .Greek v0_96 = 9085 := ⟨rfl, rfl⟩

/-- Luke 2:18 (Pym 71, 9955). -/
def v0_97 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 71 ∧ verseTotal .Greek v0_97 = 9955 := ⟨rfl, rfl⟩

/-- Luke 2:19 (Pym 61, 6214). -/
def v0_98 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 61 ∧ verseTotal .Greek v0_98 = 6214 := ⟨rfl, rfl⟩

/-- Luke 2:20 (Pym 100, 9427). -/
def v0_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 100 ∧ verseTotal .Greek v0_99 = 9427 := ⟨rfl, rfl⟩

/-- Luke 2:21 (Pym 125, 13273). -/
def v0_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Eta, .Mu, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 125 ∧ verseTotal .Greek v0_100 = 13273 := ⟨rfl, rfl⟩

/-- Luke 2:22 (Pym 104, 13290). -/
def v0_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 104 ∧ verseTotal .Greek v0_101 = 13290 := ⟨rfl, rfl⟩

/-- Luke 2:23 (Pym 74, 8337). -/
def v0_102 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Gamma, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Rho, .Alpha, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 74 ∧ verseTotal .Greek v0_102 = 8337 := ⟨rfl, rfl⟩

/-- Luke 2:24 (Pym 82, 11931). -/
def v0_103 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Upsilon, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Rho, .Upsilon, .Gamma, .Omicron, .Nu, .Omega, .Nu],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Nu, .Omicron, .Sigma, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 82 ∧ verseTotal .Greek v0_103 = 11931 := ⟨rfl, rfl⟩

/-- Luke 2:25 (Pym 130, 13589). -/
def v0_104 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Alpha, .Beta, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 130 ∧ verseTotal .Greek v0_104 = 13589 := ⟨rfl, rfl⟩

/-- Luke 2:26 (Pym 87, 10488). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Epsilon, .Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Nu],
    [.Iota, .Delta, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 87 ∧ verseTotal .Greek v0_105 = 10488 := ⟨rfl, rfl⟩

/-- Luke 2:27 (Pym 121, 13536). -/
def v0_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Theta, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 121 ∧ verseTotal .Greek v0_106 = 13536 := ⟨rfl, rfl⟩

/-- Luke 2:28 (Pym 59, 4727). -/
def v0_107 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Kappa, .Alpha, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 59 ∧ verseTotal .Greek v0_107 = 4727 := ⟨rfl, rfl⟩

/-- Luke 2:29 (Pym 51, 5417). -/
def v0_108 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 51 ∧ verseTotal .Greek v0_108 = 5417 := ⟨rfl, rfl⟩

/-- Luke 2:30 (Pym 34, 4417). -/
def v0_109 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 34 ∧ verseTotal .Greek v0_109 = 4417 := ⟨rfl, rfl⟩

/-- Luke 2:31 (Pym 35, 5984). -/
def v0_110 : VerseOf .Greek := [
    [.Omicron],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Omega, .Nu]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 35 ∧ verseTotal .Greek v0_110 = 5984 := ⟨rfl, rfl⟩

/-- Luke 2:32 (Pym 42, 5727). -/
def v0_111 : VerseOf .Greek := [
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 42 ∧ verseTotal .Greek v0_111 = 5727 := ⟨rfl, rfl⟩

/-- Luke 2:33 (Pym 63, 6344). -/
def v0_112 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 63 ∧ verseTotal .Greek v0_112 = 6344 := ⟨rfl, rfl⟩

/-- Luke 2:34 (Pym 134, 14720). -/
def v0_113 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 134 ∧ verseTotal .Greek v0_113 = 14720 := ⟨rfl, rfl⟩

/-- Luke 2:35 (Pym 84, 11317). -/
def v0_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Rho, .Omicron, .Mu, .Phi, .Alpha, .Iota, .Alpha],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Iota]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 84 ∧ verseTotal .Greek v0_114 = 11317 := ⟨rfl, rfl⟩

/-- Luke 2:36 (Pym 116, 10969). -/
def v0_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Iota, .SigmaFinal],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Phi, .Alpha, .Nu, .Omicron, .Upsilon, .Eta, .Lambda],
    [.Epsilon, .Kappa],
    [.Phi, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Upsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Eta],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 116 ∧ verseTotal .Greek v0_115 = 10969 := ⟨rfl, rfl⟩

/-- Luke 2:37 (Pym 100, 12906). -/
def v0_116 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Gamma, .Delta, .Omicron, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Omega, .Nu],
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 100 ∧ verseTotal .Greek v0_116 = 12906 := ⟨rfl, rfl⟩

/-- Luke 2:38 (Pym 97, 12775). -/
def v0_117 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Nu, .Theta, .Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 97 ∧ verseTotal .Greek v0_117 = 12775 := ⟨rfl, rfl⟩

/-- Luke 2:39 (Pym 84, 8721). -/
def v0_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 84 ∧ verseTotal .Greek v0_118 = 8721 := ⟨rfl, rfl⟩

/-- Luke 2:40 (Pym 68, 6510). -/
def v0_119 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 68 ∧ verseTotal .Greek v0_119 = 6510 := ⟨rfl, rfl⟩

/-- Luke 2:41 (Pym 61, 7188). -/
def v0_120 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 61 ∧ verseTotal .Greek v0_120 = 7188 := ⟨rfl, rfl⟩

/-- Luke 2:42 (Pym 59, 7936). -/
def v0_121 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 59 ∧ verseTotal .Greek v0_121 = 7936 := ⟨rfl, rfl⟩

/-- Luke 2:43 (Pym 103, 13715). -/
def v0_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 103 ∧ verseTotal .Greek v0_122 = 13715 := ⟨rfl, rfl⟩

/-- Luke 2:44 (Pym 97, 9593). -/
def v0_123 : VerseOf .Greek := [
    [.Nu, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Delta, .Iota, .Alpha],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 97 ∧ verseTotal .Greek v0_123 = 9593 := ⟨rfl, rfl⟩

/-- Luke 2:45 (Pym 53, 6342). -/
def v0_124 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Alpha, .Nu, .Alpha, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 53 ∧ verseTotal .Greek v0_124 = 6342 := ⟨rfl, rfl⟩

/-- Luke 2:46 (Pym 108, 15334). -/
def v0_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Omega, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 108 ∧ verseTotal .Greek v0_125 = 15334 := ⟨rfl, rfl⟩

/-- Luke 2:47 (Pym 68, 7740). -/
def v0_126 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 68 ∧ verseTotal .Greek v0_126 = 7740 := ⟨rfl, rfl⟩

/-- Luke 2:48 (Pym 119, 13419). -/
def v0_127 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Alpha, .Gamma, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Delta, .Upsilon, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Sigma, .Epsilon]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 119 ∧ verseTotal .Greek v0_127 = 13419 := ⟨rfl, rfl⟩

/-- Luke 2:49 (Pym 73, 7385). -/
def v0_128 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 73 ∧ verseTotal .Greek v0_128 = 7385 := ⟨rfl, rfl⟩

/-- Luke 2:50 (Pym 38, 3910). -/
def v0_129 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 38 ∧ verseTotal .Greek v0_129 = 3910 := ⟨rfl, rfl⟩

/-- Luke 2:51 (Pym 114, 11241). -/
def v0_130 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 114 ∧ verseTotal .Greek v0_130 = 11241 := ⟨rfl, rfl⟩

/-- Luke 2:52 (Pym 61, 5989). -/
def v0_131 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 61 ∧ verseTotal .Greek v0_131 = 5989 := ⟨rfl, rfl⟩

/-- Luke 3:1 (Pym 230, 30349) — word-decomposed (long verse). -/
def v0_132_w0 : WordOf .Greek := [.Epsilon, .Nu]
def v0_132_w1 : WordOf .Greek := [.Epsilon, .Tau, .Epsilon, .Iota]
def v0_132_w2 : WordOf .Greek := [.Delta, .Epsilon]
def v0_132_w3 : WordOf .Greek := [.Pi, .Epsilon, .Nu, .Tau, .Epsilon, .Kappa, .Alpha, .Iota, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omega]
def v0_132_w4 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_132_w5 : WordOf .Greek := [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal]
def v0_132_w6 : WordOf .Greek := [.Tau, .Iota, .Beta, .Epsilon, .Rho, .Iota, .Omicron, .Upsilon]
def v0_132_w7 : WordOf .Greek := [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal]
def v0_132_w8 : WordOf .Greek := [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
def v0_132_w9 : WordOf .Greek := [.Pi, .Omicron, .Nu, .Tau, .Iota, .Omicron, .Upsilon]
def v0_132_w10 : WordOf .Greek := [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Upsilon]
def v0_132_w11 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_132_w12 : WordOf .Greek := [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal]
def v0_132_w13 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_132_w14 : WordOf .Greek := [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal]
def v0_132_w15 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_132_w16 : WordOf .Greek := [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
def v0_132_w17 : WordOf .Greek := [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon]
def v0_132_w18 : WordOf .Greek := [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon]
def v0_132_w19 : WordOf .Greek := [.Delta, .Epsilon]
def v0_132_w20 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_132_w21 : WordOf .Greek := [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon]
def v0_132_w22 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
def v0_132_w23 : WordOf .Greek := [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal]
def v0_132_w24 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_132_w25 : WordOf .Greek := [.Iota, .Tau, .Omicron, .Upsilon, .Rho, .Alpha, .Iota, .Alpha, .SigmaFinal]
def v0_132_w26 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_132_w27 : WordOf .Greek := [.Tau, .Rho, .Alpha, .Chi, .Omega, .Nu, .Iota, .Tau, .Iota, .Delta, .Omicron, .SigmaFinal]
def v0_132_w28 : WordOf .Greek := [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal]
def v0_132_w29 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_132_w30 : WordOf .Greek := [.Lambda, .Upsilon, .Sigma, .Alpha, .Nu, .Iota, .Omicron, .Upsilon]
def v0_132_w31 : WordOf .Greek := [.Tau, .Eta, .SigmaFinal]
def v0_132_w32 : WordOf .Greek := [.Alpha, .Beta, .Iota, .Lambda, .Eta, .Nu, .Eta, .SigmaFinal]
def v0_132_w33 : WordOf .Greek := [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal]
def v0_132 : VerseOf .Greek := [v0_132_w0, v0_132_w1, v0_132_w2, v0_132_w3, v0_132_w4, v0_132_w5, v0_132_w6, v0_132_w7, v0_132_w8, v0_132_w9, v0_132_w10, v0_132_w11, v0_132_w12, v0_132_w13, v0_132_w14, v0_132_w15, v0_132_w16, v0_132_w17, v0_132_w18, v0_132_w19, v0_132_w20, v0_132_w21, v0_132_w22, v0_132_w23, v0_132_w24, v0_132_w25, v0_132_w26, v0_132_w27, v0_132_w28, v0_132_w29, v0_132_w30, v0_132_w31, v0_132_w32, v0_132_w33]
theorem v0_132_pair : verseCount .Greek v0_132 = 230 ∧ verseTotal .Greek v0_132 = 30349 := ⟨rfl, rfl⟩

/-- Luke 3:2 (Pym 74, 8172). -/
def v0_133 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Zeta, .Alpha, .Chi, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 74 ∧ verseTotal .Greek v0_133 = 8172 := ⟨rfl, rfl⟩

/-- Luke 3:3 (Pym 78, 9342). -/
def v0_134 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 78 ∧ verseTotal .Greek v0_134 = 9342 := ⟨rfl, rfl⟩

/-- Luke 3:4 (Pym 112, 16856). -/
def v0_135 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Beta, .Iota, .Beta, .Lambda, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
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
theorem v0_135_pair : verseCount .Greek v0_135 = 112 ∧ verseTotal .Greek v0_135 = 16856 := ⟨rfl, rfl⟩

/-- Luke 3:5 (Pym 107, 9850). -/
def v0_136 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Phi, .Alpha, .Rho, .Alpha, .Gamma, .Xi],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Omicron, .Upsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Omicron, .Lambda, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Tau, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 107 ∧ verseTotal .Greek v0_136 = 9850 := ⟨rfl, rfl⟩

/-- Luke 3:6 (Pym 34, 4922). -/
def v0_137 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 34 ∧ verseTotal .Greek v0_137 = 4922 := ⟨rfl, rfl⟩

/-- Luke 3:7 (Pym 109, 12222). -/
def v0_138 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Iota, .Delta, .Nu, .Omega, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Upsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 109 ∧ verseTotal .Greek v0_138 = 12222 := ⟨rfl, rfl⟩

/-- Luke 3:8 (Pym 146, 16110). -/
def v0_139 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Rho, .Xi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Iota, .Theta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Iota],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 146 ∧ verseTotal .Greek v0_139 = 16110 := ⟨rfl, rfl⟩

/-- Luke 3:9 (Pym 101, 7852). -/
def v0_140 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Xi, .Iota, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Upsilon, .Rho],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 101 ∧ verseTotal .Greek v0_140 = 7852 := ⟨rfl, rfl⟩

/-- Luke 3:10 (Pym 45, 6611). -/
def v0_141 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 45 ∧ verseTotal .Greek v0_141 = 6611 := ⟨rfl, rfl⟩

/-- Luke 3:11 (Pym 85, 14521). -/
def v0_142 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Delta, .Omicron, .Tau, .Omega],
    [.Tau, .Omega],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Omega]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 85 ∧ verseTotal .Greek v0_142 = 14521 := ⟨rfl, rfl⟩

/-- Luke 3:12 (Pym 65, 5370). -/
def v0_143 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 65 ∧ verseTotal .Greek v0_143 = 5370 := ⟨rfl, rfl⟩

/-- Luke 3:13 (Pym 59, 5174). -/
def v0_144 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 59 ∧ verseTotal .Greek v0_144 = 5174 := ⟨rfl, rfl⟩

/-- Luke 3:14 (Pym 132, 15378). -/
def v0_145 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha, .Sigma, .Epsilon, .Iota, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Sigma, .Upsilon, .Kappa, .Omicron, .Phi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Omega, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 132 ∧ verseTotal .Greek v0_145 = 15378 := ⟨rfl, rfl⟩

/-- Luke 3:15 (Pym 99, 13562). -/
def v0_146 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Eta],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 99 ∧ verseTotal .Greek v0_146 = 13562 := ⟨rfl, rfl⟩

/-- Luke 3:16 (Pym 159, 21688). -/
def v0_147 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Mu, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho, .Iota]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 159 ∧ verseTotal .Greek v0_147 = 21688 := ⟨rfl, rfl⟩

/-- Luke 3:17 (Pym 117, 15017). -/
def v0_148 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Alpha, .Sigma, .Beta, .Epsilon, .Sigma, .Tau, .Omega]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 117 ∧ verseTotal .Greek v0_148 = 15017 := ⟨rfl, rfl⟩

/-- Luke 3:18 (Pym 47, 3768). -/
def v0_149 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 47 ∧ verseTotal .Greek v0_149 = 3768 := ⟨rfl, rfl⟩

/-- Luke 3:19 (Pym 114, 16351). -/
def v0_150 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu],
    [.Omicron],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 114 ∧ verseTotal .Greek v0_150 = 16351 := ⟨rfl, rfl⟩

/-- Luke 3:20 (Pym 58, 5234). -/
def v0_151 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 58 ∧ verseTotal .Greek v0_151 = 5234 := ⟨rfl, rfl⟩

/-- Luke 3:21 (Pym 93, 10039). -/
def v0_152 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Omega, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 93 ∧ verseTotal .Greek v0_152 = 10039 := ⟨rfl, rfl⟩

/-- Luke 3:22 (Pym 118, 13365). -/
def v0_153 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omega],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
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
theorem v0_153_pair : verseCount .Greek v0_153 = 118 ∧ verseTotal .Greek v0_153 = 13365 := ⟨rfl, rfl⟩

/-- Luke 3:23 (Pym 70, 11529). -/
def v0_154 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omega, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 70 ∧ verseTotal .Greek v0_154 = 11529 := ⟨rfl, rfl⟩

/-- Luke 3:24 (Pym 41, 6980). -/
def v0_155 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Tau],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Upsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Nu, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Sigma, .Eta, .Phi]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 41 ∧ verseTotal .Greek v0_155 = 6980 := ⟨rfl, rfl⟩

/-- Luke 3:25 (Pym 43, 6896). -/
def v0_156 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Tau, .Tau, .Alpha, .Theta, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Lambda, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Gamma, .Gamma, .Alpha, .Iota]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 43 ∧ verseTotal .Greek v0_156 = 6896 := ⟨rfl, rfl⟩

/-- Luke 3:26 (Pym 43, 7775). -/
def v0_157 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Alpha, .Theta],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Tau, .Tau, .Alpha, .Theta, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Mu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Sigma, .Eta, .Chi],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Delta, .Alpha]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 43 ∧ verseTotal .Greek v0_157 = 7775 := ⟨rfl, rfl⟩

/-- Luke 3:27 (Pym 46, 5815). -/
def v0_158 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Eta, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omicron, .Rho, .Omicron, .Beta, .Alpha, .Beta, .Epsilon, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Alpha, .Theta, .Iota, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Eta, .Rho, .Iota]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 46 ∧ verseTotal .Greek v0_158 = 5815 := ⟨rfl, rfl⟩

/-- Luke 3:28 (Pym 38, 5844). -/
def v0_159 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Chi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Delta, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omega, .Sigma, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Mu, .Alpha, .Delta, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Rho]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 38 ∧ verseTotal .Greek v0_159 = 5844 := ⟨rfl, rfl⟩

/-- Luke 3:29 (Pym 42, 6465). -/
def v0_160 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Iota, .Epsilon, .Zeta, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Rho, .Iota, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Tau],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Upsilon, .Iota]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 42 ∧ verseTotal .Greek v0_160 = 6465 := ⟨rfl, rfl⟩

/-- Luke 3:30 (Pym 43, 8365). -/
def v0_161 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Epsilon, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Nu, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Iota, .Alpha, .Kappa, .Iota, .Mu]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 43 ∧ verseTotal .Greek v0_161 = 8365 := ⟨rfl, rfl⟩

/-- Luke 3:31 (Pym 42, 5249). -/
def v0_162 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Tau, .Tau, .Alpha, .Theta, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Theta, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 42 ∧ verseTotal .Greek v0_162 = 5249 := ⟨rfl, rfl⟩

/-- Luke 3:32 (Pym 41, 7002). -/
def v0_163 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Sigma, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omega, .Beta, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Alpha, .Sigma, .Sigma, .Omega, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 41 ∧ verseTotal .Greek v0_163 = 7002 := ⟨rfl, rfl⟩

/-- Luke 3:33 (Pym 50, 7431). -/
def v0_164 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Iota, .Nu, .Alpha, .Delta, .Alpha, .Beta],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Rho, .Omega, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 50 ∧ verseTotal .Greek v0_164 = 7431 := ⟨rfl, rfl⟩

/-- Luke 3:34 (Pym 40, 6722). -/
def v0_165 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Chi, .Omega, .Rho]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 40 ∧ verseTotal .Greek v0_165 = 6722 := ⟨rfl, rfl⟩

/-- Luke 3:35 (Pym 39, 6630). -/
def v0_166 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Rho, .Omicron, .Upsilon, .Chi],
    [.Tau, .Omicron, .Upsilon],
    [.Rho, .Alpha, .Gamma, .Alpha, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Lambda, .Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Alpha]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 39 ∧ verseTotal .Greek v0_166 = 6630 := ⟨rfl, rfl⟩

/-- Luke 3:36 (Pym 39, 6418). -/
def v0_167 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Phi, .Alpha, .Xi, .Alpha, .Delta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omega, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Epsilon, .Chi]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 39 ∧ verseTotal .Greek v0_167 = 6418 := ⟨rfl, rfl⟩

/-- Luke 3:37 (Pym 47, 6744). -/
def v0_168 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .Chi],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Rho, .Epsilon, .Tau],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Lambda, .Epsilon, .Lambda, .Epsilon, .Eta, .Lambda],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha, .Mu]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 47 ∧ verseTotal .Greek v0_168 = 6744 := ⟨rfl, rfl⟩

/-- Luke 3:38 (Pym 27, 4882). -/
def v0_169 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Theta],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 27 ∧ verseTotal .Greek v0_169 = 4882 := ⟨rfl, rfl⟩

/-- Luke 4:1 (Pym 81, 10198). -/
def v0_170 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 81 ∧ verseTotal .Greek v0_170 = 10198 := ⟨rfl, rfl⟩

/-- Luke 4:2 (Pym 113, 11248). -/
def v0_171 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 113 ∧ verseTotal .Greek v0_171 = 11248 := ⟨rfl, rfl⟩

/-- Luke 4:3 (Pym 65, 9109). -/
def v0_172 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Tau, .Omega],
    [.Lambda, .Iota, .Theta, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 65 ∧ verseTotal .Greek v0_172 = 9109 := ⟨rfl, rfl⟩

/-- Luke 4:4 (Pym 68, 8023). -/
def v0_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi],
    [.Alpha, .Rho, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omega],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 68 ∧ verseTotal .Greek v0_173 = 8023 := ⟨rfl, rfl⟩

/-- Luke 4:5 (Pym 71, 8130). -/
def v0_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Tau, .Iota, .Gamma, .Mu, .Eta],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 71 ∧ verseTotal .Greek v0_174 = 8130 := ⟨rfl, rfl⟩

/-- Luke 4:6 (Pym 106, 13328). -/
def v0_175 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omega],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 106 ∧ verseTotal .Greek v0_175 = 13328 := ⟨rfl, rfl⟩

/-- Luke 4:7 (Pym 42, 5560). -/
def v0_176 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 42 ∧ verseTotal .Greek v0_176 = 5560 := ⟨rfl, rfl⟩

/-- Luke 4:8 (Pym 87, 10608). -/
def v0_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omega],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 87 ∧ verseTotal .Greek v0_177 = 10608 := ⟨rfl, rfl⟩

/-- Luke 4:9 (Pym 108, 12271). -/
def v0_178 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Epsilon, .Rho, .Upsilon, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Omega]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 108 ∧ verseTotal .Greek v0_178 = 12271 := ⟨rfl, rfl⟩

/-- Luke 4:10 (Pym 64, 6633). -/
def v0_179 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 64 ∧ verseTotal .Greek v0_179 = 6633 := ⟨rfl, rfl⟩

/-- Luke 4:11 (Pym 58, 6922). -/
def v0_180 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Psi, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Delta, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 58 ∧ verseTotal .Greek v0_180 = 6922 := ⟨rfl, rfl⟩

/-- Luke 4:12 (Pym 69, 6959). -/
def v0_181 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 69 ∧ verseTotal .Greek v0_181 = 6959 := ⟨rfl, rfl⟩

/-- Luke 4:13 (Pym 59, 6025). -/
def v0_182 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 59 ∧ verseTotal .Greek v0_182 = 6025 := ⟨rfl, rfl⟩

/-- Luke 4:14 (Pym 100, 11463). -/
def v0_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Mu, .Eta],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 100 ∧ verseTotal .Greek v0_183 = 11463 := ⟨rfl, rfl⟩

/-- Luke 4:15 (Pym 58, 7494). -/
def v0_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 58 ∧ verseTotal .Greek v0_184 = 7494 := ⟨rfl, rfl⟩

/-- Luke 4:16 (Pym 112, 12163). -/
def v0_185 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Tau, .Epsilon, .Theta, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Omega, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 112 ∧ verseTotal .Greek v0_185 = 12163 := ⟨rfl, rfl⟩

/-- Luke 4:17 (Pym 87, 8987). -/
def v0_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Tau, .Upsilon, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 87 ∧ verseTotal .Greek v0_186 = 8987 := ⟨rfl, rfl⟩

/-- Luke 4:18 (Pym 142, 16096). -/
def v0_187 : VerseOf .Greek := [
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Epsilon, .Iota, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Iota],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Tau, .Epsilon, .Theta, .Rho, .Alpha, .Upsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 142 ∧ verseTotal .Greek v0_187 = 16096 := ⟨rfl, rfl⟩

/-- Luke 4:19 (Pym 27, 2934). -/
def v0_188 : VerseOf .Greek := [
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Iota],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Kappa, .Tau, .Omicron, .Nu]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 27 ∧ verseTotal .Greek v0_188 = 2934 := ⟨rfl, rfl⟩

/-- Luke 4:20 (Pym 92, 11450). -/
def v0_189 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Upsilon, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 92 ∧ verseTotal .Greek v0_189 = 11450 := ⟨rfl, rfl⟩

/-- Luke 4:21 (Pym 68, 9053). -/
def v0_190 : VerseOf .Greek := [
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 68 ∧ verseTotal .Greek v0_190 = 9053 := ⟨rfl, rfl⟩

/-- Luke 4:22 (Pym 126, 17024). -/
def v0_191 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 126 ∧ verseTotal .Greek v0_191 = 17024 := ⟨rfl, rfl⟩

/-- Luke 4:23 (Pym 136, 14010). -/
def v0_192 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Alpha, .Tau, .Rho, .Epsilon],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Iota],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 136 ∧ verseTotal .Greek v0_192 = 14010 := ⟨rfl, rfl⟩

/-- Luke 4:24 (Pym 63, 7134). -/
def v0_193 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 63 ∧ verseTotal .Greek v0_193 = 7134 := ⟨rfl, rfl⟩

/-- Luke 4:25 (Pym 135, 11567). -/
def v0_194 : VerseOf .Greek := [
    [.Epsilon, .Pi],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Chi, .Eta, .Rho, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Tau, .Eta],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Lambda, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 135 ∧ verseTotal .Greek v0_194 = 11567 := ⟨rfl, rfl⟩

/-- Luke 4:26 (Pym 73, 7950). -/
def v0_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Phi, .Theta, .Eta],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Epsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Chi, .Eta, .Rho, .Alpha, .Nu]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 73 ∧ verseTotal .Greek v0_195 = 7950 := ⟨rfl, rfl⟩

/-- Luke 4:27 (Pym 91, 9387). -/
def v0_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Nu, .Alpha, .Iota, .Mu, .Alpha, .Nu],
    [.Omicron],
    [.Sigma, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 91 ∧ verseTotal .Greek v0_196 = 9387 := ⟨rfl, rfl⟩

/-- Luke 4:28 (Pym 50, 6123). -/
def v0_197 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Upsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 50 ∧ verseTotal .Greek v0_197 = 6123 := ⟨rfl, rfl⟩

/-- Luke 4:29 (Pym 115, 16876). -/
def v0_198 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Phi, .Rho, .Upsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Eta, .Mu, .Nu, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 115 ∧ verseTotal .Greek v0_198 = 16876 := ⟨rfl, rfl⟩

/-- Luke 4:30 (Pym 36, 5204). -/
def v0_199 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 36 ∧ verseTotal .Greek v0_199 = 5204 := ⟨rfl, rfl⟩

/-- Luke 4:31 (Pym 74, 6536). -/
def v0_200 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 74 ∧ verseTotal .Greek v0_200 = 6536 := ⟨rfl, rfl⟩

/-- Luke 4:32 (Pym 56, 6163). -/
def v0_201 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 56 ∧ verseTotal .Greek v0_201 = 6163 := ⟨rfl, rfl⟩

/-- Luke 4:33 (Pym 75, 8583). -/
def v0_202 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 75 ∧ verseTotal .Greek v0_202 = 8583 := ⟨rfl, rfl⟩

/-- Luke 4:34 (Pym 68, 4966). -/
def v0_203 : VerseOf .Greek := [
    [.Epsilon, .Alpha],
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
theorem v0_203_pair : verseCount .Greek v0_203 = 68 ∧ verseTotal .Greek v0_203 = 4966 := ⟨rfl, rfl⟩

/-- Luke 4:35 (Pym 117, 13624). -/
def v0_204 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Phi, .Iota, .Mu, .Omega, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Iota, .Psi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Beta, .Lambda, .Alpha, .Psi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 117 ∧ verseTotal .Greek v0_204 = 13624 := ⟨rfl, rfl⟩

/-- Luke 4:36 (Pym 139, 12553). -/
def v0_205 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Theta, .Alpha, .Mu, .Beta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 139 ∧ verseTotal .Greek v0_205 = 12553 := ⟨rfl, rfl⟩

/-- Luke 4:37 (Pym 52, 7265). -/
def v0_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Eta, .Chi, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 52 ∧ verseTotal .Greek v0_206 = 7265 := ⟨rfl, rfl⟩

/-- Luke 4:38 (Pym 119, 15379). -/
def v0_207 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 119 ∧ verseTotal .Greek v0_207 = 15379 := ⟨rfl, rfl⟩

/-- Luke 4:39 (Pym 85, 10386). -/
def v0_208 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 85 ∧ verseTotal .Greek v0_208 = 10386 := ⟨rfl, rfl⟩

/-- Luke 4:40 (Pym 132, 16355). -/
def v0_209 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Sigma, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 132 ∧ verseTotal .Greek v0_209 = 16355 := ⟨rfl, rfl⟩

/-- Luke 4:41 (Pym 127, 12992). -/
def v0_210 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 127 ∧ verseTotal .Greek v0_210 = 12992 := ⟨rfl, rfl⟩

/-- Luke 4:42 (Pym 124, 13737). -/
def v0_211 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 124 ∧ verseTotal .Greek v0_211 = 13737 := ⟨rfl, rfl⟩

/-- Luke 4:43 (Pym 100, 9191). -/
def v0_212 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta, .Nu]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 100 ∧ verseTotal .Greek v0_212 = 9191 := ⟨rfl, rfl⟩

/-- Luke 4:44 (Pym 39, 5445). -/
def v0_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 39 ∧ verseTotal .Greek v0_213 = 5445 := ⟨rfl, rfl⟩

/-- Luke 5:1 (Pym 98, 11192). -/
def v0_214 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .Rho, .Epsilon, .Tau]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 98 ∧ verseTotal .Greek v0_214 = 11192 := ⟨rfl, rfl⟩

/-- Luke 5:2 (Pym 76, 7511). -/
def v0_215 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Lambda, .Upsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 76 ∧ verseTotal .Greek v0_215 = 7511 := ⟨rfl, rfl⟩

/-- Luke 5:3 (Pym 109, 12363). -/
def v0_216 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Beta, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega, .Nu],
    [.Omicron],
    [.Eta, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 109 ∧ verseTotal .Greek v0_216 = 12363 := ⟨rfl, rfl⟩

/-- Luke 5:4 (Pym 85, 9979). -/
def v0_217 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Alpha, .Nu]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 85 ∧ verseTotal .Greek v0_217 = 9979 := ⟨rfl, rfl⟩

/-- Luke 5:5 (Pym 97, 10715). -/
def v0_218 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Delta, .Iota],
    [.Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Iota, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Omega],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 97 ∧ verseTotal .Greek v0_218 = 10715 := ⟨rfl, rfl⟩

/-- Luke 5:6 (Pym 71, 9510). -/
def v0_219 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Rho, .Rho, .Eta, .Sigma, .Sigma, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 71 ∧ verseTotal .Greek v0_219 = 9510 := ⟨rfl, rfl⟩

/-- Luke 5:7 (Pym 118, 14369). -/
def v0_220 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Beta, .Upsilon, .Theta, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 118 ∧ verseTotal .Greek v0_220 = 14369 := ⟨rfl, rfl⟩

/-- Luke 5:8 (Pym 85, 9454). -/
def v0_221 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Alpha, .Sigma, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 85 ∧ verseTotal .Greek v0_221 = 9454 := ⟨rfl, rfl⟩

/-- Luke 5:9 (Pym 72, 11271). -/
def v0_222 : VerseOf .Greek := [
    [.Theta, .Alpha, .Mu, .Beta, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Sigma, .Chi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu],
    [.Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 72 ∧ verseTotal .Greek v0_222 = 11271 := ⟨rfl, rfl⟩

/-- Luke 5:10 (Pym 126, 17700). -/
def v0_223 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Eta],
    [.Zeta, .Omega, .Gamma, .Rho, .Omega, .Nu]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 126 ∧ verseTotal .Greek v0_223 = 17700 := ⟨rfl, rfl⟩

/-- Luke 5:11 (Pym 58, 5851). -/
def v0_224 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 58 ∧ verseTotal .Greek v0_224 = 5851 := ⟨rfl, rfl⟩

/-- Luke 5:12 (Pym 140, 15065). -/
def v0_225 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Pi, .Lambda, .Eta, .Rho, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Pi, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Eta, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 140 ∧ verseTotal .Greek v0_225 = 15065 := ⟨rfl, rfl⟩

/-- Luke 5:13 (Pym 78, 9512). -/
def v0_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Lambda, .Epsilon, .Pi, .Rho, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 78 ∧ verseTotal .Greek v0_226 = 9512 := ⟨rfl, rfl⟩

/-- Luke 5:14 (Pym 138, 15438). -/
def v0_227 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 138 ∧ verseTotal .Greek v0_227 = 15438 := ⟨rfl, rfl⟩

/-- Luke 5:15 (Pym 97, 11479). -/
def v0_228 : VerseOf .Greek := [
    [.Delta, .Iota, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 97 ∧ verseTotal .Greek v0_228 = 11479 := ⟨rfl, rfl⟩

/-- Luke 5:16 (Pym 46, 6858). -/
def v0_229 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Chi, .Omega, .Rho, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 46 ∧ verseTotal .Greek v0_229 = 6858 := ⟨rfl, rfl⟩

/-- Luke 5:17 (Pym 182, 15718). -/
def v0_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 182 ∧ verseTotal .Greek v0_230 = 15718 := ⟨rfl, rfl⟩

/-- Luke 5:18 (Pym 102, 9425). -/
def v0_231 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 102 ∧ verseTotal .Greek v0_231 = 9425 := ⟨rfl, rfl⟩

/-- Luke 5:19 (Pym 129, 15686). -/
def v0_232 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Mu, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Rho, .Alpha, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Lambda, .Iota, .Nu, .Iota, .Delta, .Iota, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 129 ∧ verseTotal .Greek v0_232 = 15686 := ⟨rfl, rfl⟩

/-- Luke 5:20 (Pym 57, 7740). -/
def v0_233 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 57 ∧ verseTotal .Greek v0_233 = 7740 := ⟨rfl, rfl⟩

/-- Luke 5:21 (Pym 126, 10242). -/
def v0_234 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 126 ∧ verseTotal .Greek v0_234 = 10242 := ⟨rfl, rfl⟩

/-- Luke 5:22 (Pym 95, 10686). -/
def v0_235 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 95 ∧ verseTotal .Greek v0_235 = 10686 := ⟨rfl, rfl⟩

/-- Luke 5:23 (Pym 73, 6944). -/
def v0_236 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 73 ∧ verseTotal .Greek v0_236 = 6944 := ⟨rfl, rfl⟩

/-- Luke 5:24 (Pym 140, 15587). -/
def v0_237 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Lambda, .Iota, .Nu, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 140 ∧ verseTotal .Greek v0_237 = 15587 := ⟨rfl, rfl⟩

/-- Luke 5:25 (Pym 84, 9694). -/
def v0_238 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 84 ∧ verseTotal .Greek v0_238 = 9694 := ⟨rfl, rfl⟩

/-- Luke 5:26 (Pym 93, 6226). -/
def v0_239 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Xi, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 93 ∧ verseTotal .Greek v0_239 = 6226 := ⟨rfl, rfl⟩

/-- Luke 5:27 (Pym 95, 8897). -/
def v0_240 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 95 ∧ verseTotal .Greek v0_240 = 8897 := ⟨rfl, rfl⟩

/-- Luke 5:28 (Pym 37, 4631). -/
def v0_241 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 37 ∧ verseTotal .Greek v0_241 = 4631 := ⟨rfl, rfl⟩

/-- Luke 5:29 (Pym 102, 12702). -/
def v0_242 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Omicron, .Chi, .Eta, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 102 ∧ verseTotal .Greek v0_242 = 12702 := ⟨rfl, rfl⟩

/-- Luke 5:30 (Pym 118, 14823). -/
def v0_243 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 118 ∧ verseTotal .Greek v0_243 = 14823 := ⟨rfl, rfl⟩

/-- Luke 5:31 (Pym 87, 10509). -/
def v0_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Alpha, .Tau, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 87 ∧ verseTotal .Greek v0_244 = 10509 := ⟨rfl, rfl⟩

/-- Luke 5:32 (Pym 51, 4701). -/
def v0_245 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .Nu]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 51 ∧ verseTotal .Greek v0_245 = 4701 := ⟨rfl, rfl⟩

/-- Luke 5:33 (Pym 119, 13381). -/
def v0_246 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Upsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 119 ∧ verseTotal .Greek v0_246 = 13381 := ⟨rfl, rfl⟩

/-- Luke 5:34 (Pym 87, 13906). -/
def v0_247 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 87 ∧ verseTotal .Greek v0_247 = 13906 := ⟨rfl, rfl⟩

/-- Luke 5:35 (Pym 83, 8666). -/
def v0_248 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Theta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Nu, .Upsilon, .Mu, .Phi, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 83 ∧ verseTotal .Greek v0_248 = 8666 := ⟨rfl, rfl⟩

/-- Luke 5:36 (Pym 167, 16112). -/
def v0_249 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Chi, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta, .Gamma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Chi, .Iota, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omega],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 167 ∧ verseTotal .Greek v0_249 = 16112 := ⟨rfl, rfl⟩

/-- Luke 5:37 (Pym 114, 10094). -/
def v0_250 : VerseOf .Greek := [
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
    [.Mu, .Eta, .Gamma, .Epsilon],
    [.Rho, .Eta, .Xi, .Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Nu, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Chi, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 114 ∧ verseTotal .Greek v0_250 = 10094 := ⟨rfl, rfl⟩

/-- Luke 5:38 (Pym 36, 2809). -/
def v0_251 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Lambda, .Eta, .Tau, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 36 ∧ verseTotal .Greek v0_251 = 2809 := ⟨rfl, rfl⟩

/-- Luke 5:39 (Pym 57, 4798). -/
def v0_252 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 57 ∧ verseTotal .Greek v0_252 = 4798 := ⟨rfl, rfl⟩

/-- Luke 6:1 (Pym 109, 14286). -/
def v0_253 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Pi, .Omicron, .Rho, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Sigma, .Theta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Chi, .Upsilon, .Alpha, .SigmaFinal],
    [.Psi, .Omega, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 109 ∧ verseTotal .Greek v0_253 = 14286 := ⟨rfl, rfl⟩

/-- Luke 6:2 (Pym 56, 6568). -/
def v0_254 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 56 ∧ verseTotal .Greek v0_254 = 6568 := ⟨rfl, rfl⟩

/-- Luke 6:3 (Pym 103, 11369). -/
def v0_255 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Omicron, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 103 ∧ verseTotal .Greek v0_255 = 11369 := ⟨rfl, rfl⟩

/-- Luke 6:4 (Pym 124, 16485). -/
def v0_256 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 124 ∧ verseTotal .Greek v0_256 = 16485 := ⟨rfl, rfl⟩

/-- Luke 6:5 (Pym 53, 7251). -/
def v0_257 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 53 ∧ verseTotal .Greek v0_257 = 7251 := ⟨rfl, rfl⟩

/-- Luke 6:6 (Pym 106, 10265). -/
def v0_258 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Xi, .Eta, .Rho, .Alpha]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 106 ∧ verseTotal .Greek v0_258 = 10265 := ⟨rfl, rfl⟩

/-- Luke 6:7 (Pym 87, 9741). -/
def v0_259 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 87 ∧ verseTotal .Greek v0_259 = 9741 := ⟨rfl, rfl⟩

/-- Luke 6:8 (Pym 105, 12351). -/
def v0_260 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Tau, .Omega],
    [.Xi, .Eta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 105 ∧ verseTotal .Greek v0_260 = 12351 := ⟨rfl, rfl⟩

/-- Luke 6:9 (Pym 96, 13055). -/
def v0_261 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 96 ∧ verseTotal .Greek v0_261 = 13055 := ⟨rfl, rfl⟩

/-- Luke 6:10 (Pym 93, 10599). -/
def v0_262 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 93 ∧ verseTotal .Greek v0_262 = 10599 := ⟨rfl, rfl⟩

/-- Luke 6:11 (Pym 67, 6146). -/
def v0_263 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 67 ∧ verseTotal .Greek v0_263 = 6146 := ⟨rfl, rfl⟩

/-- Luke 6:12 (Pym 100, 11059). -/
def v0_264 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Upsilon, .Kappa, .Tau, .Epsilon, .Rho, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 100 ∧ verseTotal .Greek v0_264 = 11059 := ⟨rfl, rfl⟩

/-- Luke 6:13 (Pym 97, 12087). -/
def v0_265 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Nu, .Omicron, .Mu, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 97 ∧ verseTotal .Greek v0_265 = 12087 := ⟨rfl, rfl⟩

/-- Luke 6:14 (Pym 96, 8895). -/
def v0_266 : VerseOf .Greek := [
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Nu, .Omicron, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Theta, .Omicron, .Lambda, .Omicron, .Mu, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 96 ∧ verseTotal .Greek v0_266 = 8895 := ⟨rfl, rfl⟩

/-- Luke 6:15 (Pym 65, 6639). -/
def v0_267 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Theta, .Theta, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omega, .Mu, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Alpha, .Lambda, .Phi, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Eta, .Nu]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 65 ∧ verseTotal .Greek v0_267 = 6639 := ⟨rfl, rfl⟩

/-- Luke 6:16 (Pym 50, 5125). -/
def v0_268 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Nu],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Theta],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Delta, .Omicron, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 50 ∧ verseTotal .Greek v0_268 = 5125 := ⟨rfl, rfl⟩

/-- Luke 6:17 (Pym 143, 17643). -/
def v0_269 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Delta, .Iota, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 143 ∧ verseTotal .Greek v0_269 = 17643 := ⟨rfl, rfl⟩

/-- Luke 6:18 (Pym 95, 12027). -/
def v0_270 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Nu, .Omicron, .Sigma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu, .Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 95 ∧ verseTotal .Greek v0_270 = 12027 := ⟨rfl, rfl⟩

/-- Luke 6:19 (Pym 71, 8598). -/
def v0_271 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 71 ∧ verseTotal .Greek v0_271 = 8598 := ⟨rfl, rfl⟩

/-- Luke 6:20 (Pym 104, 13372). -/
def v0_272 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 104 ∧ verseTotal .Greek v0_272 = 13372 := ⟨rfl, rfl⟩

/-- Luke 6:21 (Pym 71, 6866). -/
def v0_273 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Gamma, .Epsilon, .Lambda, .Alpha, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 71 ∧ verseTotal .Greek v0_273 = 6866 := ⟨rfl, rfl⟩

/-- Luke 6:22 (Pym 129, 17495). -/
def v0_274 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Iota, .Sigma, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 129 ∧ verseTotal .Greek v0_274 = 17495 := ⟨rfl, rfl⟩

/-- Luke 6:23 (Pym 114, 14922). -/
def v0_275 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Iota, .Rho, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 114 ∧ verseTotal .Greek v0_275 = 14922 := ⟨rfl, rfl⟩

/-- Luke 6:24 (Pym 52, 6323). -/
def v0_276 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 52 ∧ verseTotal .Greek v0_276 = 6323 := ⟨rfl, rfl⟩

/-- Luke 6:25 (Pym 78, 7708). -/
def v0_277 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Epsilon, .Lambda, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 78 ∧ verseTotal .Greek v0_277 = 7708 := ⟨rfl, rfl⟩

/-- Luke 6:26 (Pym 92, 13049). -/
def v0_278 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 92 ∧ verseTotal .Greek v0_278 = 13049 := ⟨rfl, rfl⟩

/-- Luke 6:27 (Pym 75, 10968). -/
def v0_279 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 75 ∧ verseTotal .Greek v0_279 = 10968 := ⟨rfl, rfl⟩

/-- Luke 6:28 (Pym 63, 9562). -/
def v0_280 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Epsilon, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 63 ∧ verseTotal .Greek v0_280 = 9562 := ⟨rfl, rfl⟩

/-- Luke 6:29 (Pym 92, 12094). -/
def v0_281 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu, .Tau, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Iota, .Alpha, .Gamma, .Omicron, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 92 ∧ verseTotal .Greek v0_281 = 12094 := ⟨rfl, rfl⟩

/-- Luke 6:30 (Pym 50, 4985). -/
def v0_282 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Alpha, .Iota, .Tau, .Epsilon, .Iota]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 50 ∧ verseTotal .Greek v0_282 = 4985 := ⟨rfl, rfl⟩

/-- Luke 6:31 (Pym 57, 7047). -/
def v0_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 57 ∧ verseTotal .Greek v0_283 = 7047 := ⟨rfl, rfl⟩

/-- Luke 6:32 (Pym 91, 12110). -/
def v0_284 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 91 ∧ verseTotal .Greek v0_284 = 12110 := ⟨rfl, rfl⟩

/-- Luke 6:33 (Pym 85, 9151). -/
def v0_285 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 85 ∧ verseTotal .Greek v0_285 = 9151 := ⟨rfl, rfl⟩

/-- Luke 6:34 (Pym 101, 9927). -/
def v0_286 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Alpha, .Nu, .Iota, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho],
    [.Omega, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Alpha, .Beta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Sigma, .Alpha]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 101 ∧ verseTotal .Greek v0_286 = 9927 := ⟨rfl, rfl⟩

/-- Luke 6:35 (Pym 161, 19747). -/
def v0_287 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Alpha, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 161 ∧ verseTotal .Greek v0_287 = 19747 := ⟨rfl, rfl⟩

/-- Luke 6:36 (Pym 47, 6001). -/
def v0_288 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 47 ∧ verseTotal .Greek v0_288 = 6001 := ⟨rfl, rfl⟩

/-- Luke 6:37 (Pym 86, 5690). -/
def v0_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Iota, .Kappa, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Iota, .Kappa, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 86 ∧ verseTotal .Greek v0_289 = 5690 := ⟨rfl, rfl⟩

/-- Luke 6:38 (Pym 133, 14653). -/
def v0_290 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Epsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Chi, .Upsilon, .Nu, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Tau, .Rho, .Omega],
    [.Mu, .Epsilon, .Tau, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Mu, .Epsilon, .Tau, .Rho, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 133 ∧ verseTotal .Greek v0_290 = 14653 := ⟨rfl, rfl⟩

/-- Luke 6:39 (Pym 89, 9840). -/
def v0_291 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu],
    [.Omicron, .Delta, .Eta, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Theta, .Upsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Mu, .Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 89 ∧ verseTotal .Greek v0_291 = 9840 := ⟨rfl, rfl⟩

/-- Luke 6:40 (Pym 73, 7907). -/
def v0_292 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 73 ∧ verseTotal .Greek v0_292 = 7907 := ⟨rfl, rfl⟩

/-- Luke 6:41 (Pym 84, 12832). -/
def v0_293 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Delta, .Iota, .Omega],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 84 ∧ verseTotal .Greek v0_293 = 12832 := ⟨rfl, rfl⟩

/-- Luke 6:42 (Pym 205, 32312) — word-decomposed (long verse). -/
def v0_294_w0 : WordOf .Greek := [.Pi, .Omega, .SigmaFinal]
def v0_294_w1 : WordOf .Greek := [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota]
def v0_294_w2 : WordOf .Greek := [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu]
def v0_294_w3 : WordOf .Greek := [.Tau, .Omega]
def v0_294_w4 : WordOf .Greek := [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega]
def v0_294_w5 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_294_w6 : WordOf .Greek := [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Epsilon]
def v0_294_w7 : WordOf .Greek := [.Alpha, .Phi, .Epsilon, .SigmaFinal]
def v0_294_w8 : WordOf .Greek := [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omega]
def v0_294_w9 : WordOf .Greek := [.Tau, .Omicron]
def v0_294_w10 : WordOf .Greek := [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal]
def v0_294_w11 : WordOf .Greek := [.Tau, .Omicron]
def v0_294_w12 : WordOf .Greek := [.Epsilon, .Nu]
def v0_294_w13 : WordOf .Greek := [.Tau, .Omega]
def v0_294_w14 : WordOf .Greek := [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega]
def v0_294_w15 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_294_w16 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal]
def v0_294_w17 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_294_w18 : WordOf .Greek := [.Epsilon, .Nu]
def v0_294_w19 : WordOf .Greek := [.Tau, .Omega]
def v0_294_w20 : WordOf .Greek := [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega]
def v0_294_w21 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_294_w22 : WordOf .Greek := [.Delta, .Omicron, .Kappa, .Omicron, .Nu]
def v0_294_w23 : WordOf .Greek := [.Omicron, .Upsilon]
def v0_294_w24 : WordOf .Greek := [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu]
def v0_294_w25 : WordOf .Greek := [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha]
def v0_294_w26 : WordOf .Greek := [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon]
def v0_294_w27 : WordOf .Greek := [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu]
def v0_294_w28 : WordOf .Greek := [.Tau, .Eta, .Nu]
def v0_294_w29 : WordOf .Greek := [.Delta, .Omicron, .Kappa, .Omicron, .Nu]
def v0_294_w30 : WordOf .Greek := [.Epsilon, .Kappa]
def v0_294_w31 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_294_w32 : WordOf .Greek := [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon]
def v0_294_w33 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_294_w34 : WordOf .Greek := [.Kappa, .Alpha, .Iota]
def v0_294_w35 : WordOf .Greek := [.Tau, .Omicron, .Tau, .Epsilon]
def v0_294_w36 : WordOf .Greek := [.Delta, .Iota, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Iota, .SigmaFinal]
def v0_294_w37 : WordOf .Greek := [.Tau, .Omicron]
def v0_294_w38 : WordOf .Greek := [.Kappa, .Alpha, .Rho, .Phi, .Omicron, .SigmaFinal]
def v0_294_w39 : WordOf .Greek := [.Tau, .Omicron]
def v0_294_w40 : WordOf .Greek := [.Epsilon, .Nu]
def v0_294_w41 : WordOf .Greek := [.Tau, .Omega]
def v0_294_w42 : WordOf .Greek := [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omega]
def v0_294_w43 : WordOf .Greek := [.Tau, .Omicron, .Upsilon]
def v0_294_w44 : WordOf .Greek := [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon]
def v0_294_w45 : WordOf .Greek := [.Sigma, .Omicron, .Upsilon]
def v0_294_w46 : WordOf .Greek := [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu]
def v0_294 : VerseOf .Greek := [v0_294_w0, v0_294_w1, v0_294_w2, v0_294_w3, v0_294_w4, v0_294_w5, v0_294_w6, v0_294_w7, v0_294_w8, v0_294_w9, v0_294_w10, v0_294_w11, v0_294_w12, v0_294_w13, v0_294_w14, v0_294_w15, v0_294_w16, v0_294_w17, v0_294_w18, v0_294_w19, v0_294_w20, v0_294_w21, v0_294_w22, v0_294_w23, v0_294_w24, v0_294_w25, v0_294_w26, v0_294_w27, v0_294_w28, v0_294_w29, v0_294_w30, v0_294_w31, v0_294_w32, v0_294_w33, v0_294_w34, v0_294_w35, v0_294_w36, v0_294_w37, v0_294_w38, v0_294_w39, v0_294_w40, v0_294_w41, v0_294_w42, v0_294_w43, v0_294_w44, v0_294_w45, v0_294_w46]
theorem v0_294_pair : verseCount .Greek v0_294 = 205 ∧ verseTotal .Greek v0_294 = 32312 := ⟨rfl, rfl⟩

/-- Luke 6:43 (Pym 79, 5701). -/
def v0_295 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 79 ∧ verseTotal .Greek v0_295 = 5701 := ⟨rfl, rfl⟩

/-- Luke 6:44 (Pym 99, 12610). -/
def v0_296 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Omega, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Phi, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Rho, .Upsilon, .Gamma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 99 ∧ verseTotal .Greek v0_296 = 12610 := ⟨rfl, rfl⟩

/-- Luke 6:45 (Pym 147, 15744). -/
def v0_297 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 147 ∧ verseTotal .Greek v0_297 = 15744 := ⟨rfl, rfl⟩

/-- Luke 6:46 (Pym 40, 3625). -/
def v0_298 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 40 ∧ verseTotal .Greek v0_298 = 3625 := ⟨rfl, rfl⟩

/-- Luke 6:47 (Pym 80, 11707). -/
def v0_299 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 80 ∧ verseTotal .Greek v0_299 = 11707 := ⟨rfl, rfl⟩

/-- Luke 6:48 (Pym 189, 16951). -/
def v0_300 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Kappa, .Alpha, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Theta, .Upsilon, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Nu],
    [.Pi, .Lambda, .Eta, .Mu, .Mu, .Upsilon, .Rho, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Eta, .Xi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 189 ∧ verseTotal .Greek v0_300 = 16951 := ⟨rfl, rfl⟩

/-- Luke 6:49 (Pym 154, 14005). -/
def v0_301 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Eta, .Xi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Tau, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 154 ∧ verseTotal .Greek v0_301 = 14005 := ⟨rfl, rfl⟩

/-- Luke 7:1 (Pym 72, 7738). -/
def v0_302 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 72 ∧ verseTotal .Greek v0_302 = 7738 := ⟨rfl, rfl⟩

/-- Luke 7:2 (Pym 64, 9589). -/
def v0_303 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Alpha, .Nu],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu, .Tau, .Iota, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 64 ∧ verseTotal .Greek v0_303 = 9589 := ⟨rfl, rfl⟩

/-- Luke 7:3 (Pym 104, 17226). -/
def v0_304 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 104 ∧ verseTotal .Greek v0_304 = 17226 := ⟨rfl, rfl⟩

/-- Luke 7:4 (Pym 87, 9668). -/
def v0_305 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Xi, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 87 ∧ verseTotal .Greek v0_305 = 9668 := ⟨rfl, rfl⟩

/-- Luke 7:5 (Pym 53, 6042). -/
def v0_306 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 53 ∧ verseTotal .Greek v0_306 = 6042 := ⟨rfl, rfl⟩

/-- Luke 7:6 (Pym 156, 19305). -/
def v0_307 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Upsilon, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .SigmaFinal]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 156 ∧ verseTotal .Greek v0_307 = 19305 := ⟨rfl, rfl⟩

/-- Luke 7:7 (Pym 61, 6367). -/
def v0_308 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Xi, .Iota, .Omega, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Theta, .Eta, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 61 ∧ verseTotal .Greek v0_308 = 6367 := ⟨rfl, rfl⟩

/-- Luke 7:8 (Pym 153, 22434). -/
def v0_309 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Upsilon, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 153 ∧ verseTotal .Greek v0_309 = 22434 := ⟨rfl, rfl⟩

/-- Luke 7:9 (Pym 114, 17346). -/
def v0_310 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 114 ∧ verseTotal .Greek v0_310 = 17346 := ⟨rfl, rfl⟩

/-- Luke 7:10 (Pym 63, 7135). -/
def v0_311 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Mu, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 63 ∧ verseTotal .Greek v0_311 = 7135 := ⟨rfl, rfl⟩

/-- Luke 7:11 (Pym 95, 10547). -/
def v0_312 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Nu, .Alpha, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 95 ∧ verseTotal .Greek v0_312 = 10547 := ⟨rfl, rfl⟩

/-- Luke 7:12 (Pym 122, 15388). -/
def v0_313 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Upsilon, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta, .Nu],
    [.Chi, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 122 ∧ verseTotal .Greek v0_313 = 15388 := ⟨rfl, rfl⟩

/-- Luke 7:13 (Pym 56, 5518). -/
def v0_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 56 ∧ verseTotal .Greek v0_314 = 5518 := ⟨rfl, rfl⟩

/-- Luke 7:14 (Pym 78, 7871). -/
def v0_315 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Rho, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Tau, .Iota]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 78 ∧ verseTotal .Greek v0_315 = 7871 := ⟨rfl, rfl⟩

/-- Luke 7:15 (Pym 61, 5266). -/
def v0_316 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 61 ∧ verseTotal .Greek v0_316 = 5266 := ⟨rfl, rfl⟩

/-- Luke 7:16 (Pym 106, 9175). -/
def v0_317 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Epsilon, .Psi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 106 ∧ verseTotal .Greek v0_317 = 9175 := ⟨rfl, rfl⟩

/-- Luke 7:17 (Pym 61, 7137). -/
def v0_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omega]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 61 ∧ verseTotal .Greek v0_318 = 7137 := ⟨rfl, rfl⟩

/-- Luke 7:18 (Pym 98, 13013). -/
def v0_319 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 98 ∧ verseTotal .Greek v0_319 = 13013 := ⟨rfl, rfl⟩

/-- Luke 7:19 (Pym 56, 6746). -/
def v0_320 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 56 ∧ verseTotal .Greek v0_320 = 6746 := ⟨rfl, rfl⟩

/-- Luke 7:20 (Pym 110, 10572). -/
def v0_321 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 110 ∧ verseTotal .Greek v0_321 = 10572 := ⟨rfl, rfl⟩

/-- Luke 7:21 (Pym 102, 12273). -/
def v0_322 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Omicron, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 102 ∧ verseTotal .Greek v0_322 = 12273 := ⟨rfl, rfl⟩

/-- Luke 7:22 (Pym 173, 17698). -/
def v0_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Epsilon],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta],
    [.Alpha],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Chi, .Omega, .Lambda, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Pi, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Omega, .Phi, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 173 ∧ verseTotal .Greek v0_323 = 17698 := ⟨rfl, rfl⟩

/-- Luke 7:23 (Pym 40, 2125). -/
def v0_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 40 ∧ verseTotal .Greek v0_324 = 2125 := ⟨rfl, rfl⟩

/-- Luke 7:24 (Pym 124, 14094). -/
def v0_325 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 124 ∧ verseTotal .Greek v0_325 = 14094 := ⟨rfl, rfl⟩

/-- Luke 7:25 (Pym 117, 11677). -/
def v0_326 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Phi, .Iota, .Epsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omega],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Upsilon, .Phi, .Eta],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 117 ∧ verseTotal .Greek v0_326 = 11677 := ⟨rfl, rfl⟩

/-- Luke 7:26 (Pym 61, 6133). -/
def v0_327 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Alpha, .Tau, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 61 ∧ verseTotal .Greek v0_327 = 6133 := ⟨rfl, rfl⟩

/-- Luke 7:27 (Pym 101, 12469). -/
def v0_328 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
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
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 101 ∧ verseTotal .Greek v0_328 = 12469 := ⟨rfl, rfl⟩

/-- Luke 7:28 (Pym 99, 12488). -/
def v0_329 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 99 ∧ verseTotal .Greek v0_329 = 12488 := ⟨rfl, rfl⟩

/-- Luke 7:29 (Pym 76, 8084). -/
def v0_330 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 76 ∧ verseTotal .Greek v0_330 = 8084 := ⟨rfl, rfl⟩

/-- Luke 7:30 (Pym 80, 8577). -/
def v0_331 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 80 ∧ verseTotal .Greek v0_331 = 8577 := ⟨rfl, rfl⟩

/-- Luke 7:31 (Pym 60, 8487). -/
def v0_332 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 60 ∧ verseTotal .Greek v0_332 = 8487 := ⟨rfl, rfl⟩

/-- Luke 7:32 (Pym 123, 10792). -/
def v0_333 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta, .Upsilon, .Lambda, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Rho, .Chi, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Theta, .Rho, .Eta, .Nu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 123 ∧ verseTotal .Greek v0_333 = 10792 := ⟨rfl, rfl⟩

/-- Luke 7:33 (Pym 77, 7471). -/
def v0_334 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 77 ∧ verseTotal .Greek v0_334 = 7471 := ⟨rfl, rfl⟩

/-- Luke 7:34 (Pym 100, 14496). -/
def v0_335 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Nu, .Omicron, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 100 ∧ verseTotal .Greek v0_335 = 14496 := ⟨rfl, rfl⟩

/-- Luke 7:35 (Pym 41, 6403). -/
def v0_336 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 41 ∧ verseTotal .Greek v0_336 = 6403 := ⟨rfl, rfl⟩

/-- Luke 7:36 (Pym 85, 11920). -/
def v0_337 : VerseOf .Greek := [
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Alpha, .Gamma, .Eta],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Iota, .Theta, .Eta]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 85 ∧ verseTotal .Greek v0_337 = 11920 := ⟨rfl, rfl⟩

/-- Luke 7:37 (Pym 104, 10393). -/
def v0_338 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Alpha, .Beta, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 104 ∧ verseTotal .Greek v0_338 = 10393 := ⟨rfl, rfl⟩

/-- Luke 7:38 (Pym 157, 20490). -/
def v0_339 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Sigma, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Beta, .Rho, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Rho, .Iota, .Xi, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Mu, .Alpha, .Sigma, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Epsilon, .Iota, .Phi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Upsilon, .Rho, .Omega]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 157 ∧ verseTotal .Greek v0_339 = 20490 := ⟨rfl, rfl⟩

/-- Luke 7:39 (Pym 124, 15977). -/
def v0_340 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Tau, .Alpha, .Pi, .Eta],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 124 ∧ verseTotal .Greek v0_340 = 15977 := ⟨rfl, rfl⟩

/-- Luke 7:40 (Pym 74, 7392). -/
def v0_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Phi, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 74 ∧ verseTotal .Greek v0_341 = 7392 := ⟨rfl, rfl⟩

/-- Luke 7:41 (Pym 77, 7551). -/
def v0_342 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Rho, .Epsilon, .Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Alpha, .Nu, .Iota, .Sigma, .Tau, .Eta],
    [.Tau, .Iota, .Nu, .Iota],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Alpha],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 77 ∧ verseTotal .Greek v0_342 = 7551 := ⟨rfl, rfl⟩

/-- Luke 7:42 (Pym 72, 10698). -/
def v0_343 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 72 ∧ verseTotal .Greek v0_343 = 10698 := ⟨rfl, rfl⟩

/-- Luke 7:43 (Pym 75, 9606). -/
def v0_344 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omega],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Rho, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 75 ∧ verseTotal .Greek v0_344 = 9606 := ⟨rfl, rfl⟩

/-- Luke 7:44 (Pym 169, 18838). -/
def v0_345 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Epsilon, .Phi, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Beta, .Rho, .Epsilon, .Xi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Rho, .Iota, .Xi, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Mu, .Alpha, .Xi, .Epsilon, .Nu]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 169 ∧ verseTotal .Greek v0_345 = 18838 := ⟨rfl, rfl⟩

/-- Luke 7:45 (Pym 69, 8070). -/
def v0_346 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 69 ∧ verseTotal .Greek v0_346 = 8070 := ⟨rfl, rfl⟩

/-- Luke 7:46 (Pym 57, 8473). -/
def v0_347 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Mu, .Upsilon, .Rho, .Omega],
    [.Eta, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 57 ∧ verseTotal .Greek v0_347 = 8473 := ⟨rfl, rfl⟩

/-- Luke 7:47 (Pym 87, 9134). -/
def v0_348 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 87 ∧ verseTotal .Greek v0_348 = 9134 := ⟨rfl, rfl⟩

/-- Luke 7:48 (Pym 32, 3679). -/
def v0_349 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 32 ∧ verseTotal .Greek v0_349 = 3679 := ⟨rfl, rfl⟩

/-- Luke 7:49 (Pym 74, 6604). -/
def v0_350 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 74 ∧ verseTotal .Greek v0_350 = 6604 := ⟨rfl, rfl⟩

/-- Luke 7:50 (Pym 57, 5986). -/
def v0_351 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Kappa, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 57 ∧ verseTotal .Greek v0_351 = 5986 := ⟨rfl, rfl⟩

/-- Luke 8:1 (Pym 117, 13443). -/
def v0_352 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Delta, .Epsilon, .Upsilon, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 117 ∧ verseTotal .Greek v0_352 = 13443 := ⟨rfl, rfl⟩

/-- Luke 8:2 (Pym 117, 9534). -/
def v0_353 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 117 ∧ verseTotal .Greek v0_353 = 9534 := ⟨rfl, rfl⟩

/-- Luke 8:3 (Pym 102, 13432). -/
def v0_354 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Chi, .Omicron, .Upsilon, .Zeta, .Alpha],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 102 ∧ verseTotal .Greek v0_354 = 13432 := ⟨rfl, rfl⟩

/-- Luke 8:4 (Pym 77, 8645). -/
def v0_355 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Iota, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 77 ∧ verseTotal .Greek v0_355 = 8645 := ⟨rfl, rfl⟩

/-- Luke 8:5 (Pym 128, 13593). -/
def v0_356 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Phi, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 128 ∧ verseTotal .Greek v0_356 = 13593 := ⟨rfl, rfl⟩

/-- Luke 8:6 (Pym 63, 4622). -/
def v0_357 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Iota, .Kappa, .Mu, .Alpha, .Delta, .Alpha]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 63 ∧ verseTotal .Greek v0_357 = 4622 := ⟨rfl, rfl⟩

/-- Luke 8:7 (Pym 66, 7095). -/
def v0_358 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Phi, .Upsilon, .Epsilon, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Pi, .Nu, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 66 ∧ verseTotal .Greek v0_358 = 7095 := ⟨rfl, rfl⟩

/-- Luke 8:8 (Pym 108, 12932). -/
def v0_359 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Pi, .Lambda, .Alpha, .Sigma, .Iota, .Omicron, .Nu, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 108 ∧ verseTotal .Greek v0_359 = 12932 := ⟨rfl, rfl⟩

/-- Luke 8:9 (Pym 48, 6135). -/
def v0_360 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota, .Eta],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 48 ∧ verseTotal .Greek v0_360 = 6135 := ⟨rfl, rfl⟩

/-- Luke 8:10 (Pym 123, 12170). -/
def v0_361 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Iota, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 123 ∧ verseTotal .Greek v0_361 = 12170 := ⟨rfl, rfl⟩

/-- Luke 8:11 (Pym 45, 4635). -/
def v0_362 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta],
    [.Omicron],
    [.Sigma, .Pi, .Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 45 ∧ verseTotal .Greek v0_362 = 4635 := ⟨rfl, rfl⟩

/-- Luke 8:12 (Pym 110, 11494). -/
def v0_363 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 110 ∧ verseTotal .Greek v0_363 = 11494 := ⟨rfl, rfl⟩

/-- Luke 8:13 (Pym 131, 15237). -/
def v0_364 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Phi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 131 ∧ verseTotal .Greek v0_364 = 15237 := ⟨rfl, rfl⟩

/-- Luke 8:14 (Pym 125, 14111). -/
def v0_365 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Omicron, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Iota, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Nu, .Iota, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 125 ∧ verseTotal .Greek v0_365 = 14111 := ⟨rfl, rfl⟩

/-- Luke 8:15 (Pym 104, 8906). -/
def v0_366 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Lambda, .Eta],
    [.Gamma, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 104 ∧ verseTotal .Greek v0_366 = 8906 := ⟨rfl, rfl⟩

/-- Luke 8:16 (Pym 110, 14028). -/
def v0_367 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Upsilon, .Chi, .Nu, .Omicron, .Nu],
    [.Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Eta],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Kappa, .Lambda, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Pi, .Iota],
    [.Lambda, .Upsilon, .Chi, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 110 ∧ verseTotal .Greek v0_367 = 14028 := ⟨rfl, rfl⟩

/-- Luke 8:17 (Pym 77, 8559). -/
def v0_368 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Upsilon, .Phi, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 77 ∧ verseTotal .Greek v0_368 = 8559 := ⟨rfl, rfl⟩

/-- Luke 8:18 (Pym 85, 9753). -/
def v0_369 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Eta],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 85 ∧ verseTotal .Greek v0_369 = 9753 := ⟨rfl, rfl⟩

/-- Luke 8:19 (Pym 82, 10440). -/
def v0_370 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Tau, .Upsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 82 ∧ verseTotal .Greek v0_370 = 10440 := ⟨rfl, rfl⟩

/-- Luke 8:20 (Pym 65, 6795). -/
def v0_371 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 65 ∧ verseTotal .Greek v0_371 = 6795 := ⟨rfl, rfl⟩

/-- Luke 8:21 (Pym 97, 10116). -/
def v0_372 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 97 ∧ verseTotal .Greek v0_372 = 10116 := ⟨rfl, rfl⟩

/-- Luke 8:22 (Pym 120, 11534). -/
def v0_373 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 120 ∧ verseTotal .Greek v0_373 = 11534 := ⟨rfl, rfl⟩

/-- Luke 8:23 (Pym 87, 10386). -/
def v0_374 : VerseOf .Greek := [
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Phi, .Upsilon, .Pi, .Nu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Lambda, .Alpha, .Iota, .Lambda, .Alpha, .Psi],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 87 ∧ verseTotal .Greek v0_374 = 10386 := ⟨rfl, rfl⟩

/-- Luke 8:24 (Pym 141, 14289). -/
def v0_375 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Eta, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Lambda, .Upsilon, .Delta, .Omega, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Lambda, .Eta, .Nu, .Eta]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 141 ∧ verseTotal .Greek v0_375 = 14289 := ⟨rfl, rfl⟩

/-- Luke 8:25 (Pym 138, 17009). -/
def v0_376 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Upsilon, .Delta, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 138 ∧ verseTotal .Greek v0_376 = 17009 := ⟨rfl, rfl⟩

/-- Luke 8:26 (Pym 66, 8038). -/
def v0_377 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Rho, .Alpha, .Sigma, .Eta, .Nu, .Omega, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 66 ∧ verseTotal .Greek v0_377 = 8038 := ⟨rfl, rfl⟩

/-- Luke 8:27 (Pym 131, 14167). -/
def v0_378 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Omicron, .Nu, .Omega],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Tau, .Omicron],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Mu, .Epsilon, .Nu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Nu, .Eta, .Mu, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 131 ∧ verseTotal .Greek v0_378 = 14167 := ⟨rfl, rfl⟩

/-- Luke 8:28 (Pym 115, 13905). -/
def v0_379 : VerseOf .Greek := [
    [.Iota, .Delta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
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
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Mu, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 115 ∧ verseTotal .Greek v0_379 = 13905 := ⟨rfl, rfl⟩

/-- Luke 8:29 (Pym 186, 21222). -/
def v0_380 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Rho, .Pi, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Epsilon, .Sigma, .Mu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Delta, .Alpha, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Sigma, .Mu, .Alpha],
    [.Eta, .Lambda, .Alpha, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 186 ∧ verseTotal .Greek v0_380 = 21222 := ⟨rfl, rfl⟩

/-- Luke 8:30 (Pym 85, 7987). -/
def v0_381 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Iota, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 85 ∧ verseTotal .Greek v0_381 = 7987 := ⟨rfl, rfl⟩

/-- Luke 8:31 (Pym 57, 4849). -/
def v0_382 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Xi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Beta, .Upsilon, .Sigma, .Sigma, .Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 57 ∧ verseTotal .Greek v0_382 = 4849 := ⟨rfl, rfl⟩

/-- Luke 8:32 (Pym 116, 11676). -/
def v0_383 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Epsilon, .Lambda, .Eta],
    [.Chi, .Omicron, .Iota, .Rho, .Omega, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Omega, .Nu],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 116 ∧ verseTotal .Greek v0_383 = 11676 := ⟨rfl, rfl⟩

/-- Luke 8:33 (Pym 110, 10572). -/
def v0_384 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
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
    [.Lambda, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Pi, .Nu, .Iota, .Gamma, .Eta]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 110 ∧ verseTotal .Greek v0_384 = 10572 := ⟨rfl, rfl⟩

/-- Luke 8:34 (Pym 75, 6469). -/
def v0_385 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Beta, .Omicron, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 75 ∧ verseTotal .Greek v0_385 = 6469 := ⟨rfl, rfl⟩

/-- Luke 8:35 (Pym 152, 14208). -/
def v0_386 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 152 ∧ verseTotal .Greek v0_386 = 14208 := ⟨rfl, rfl⟩

/-- Luke 8:36 (Pym 48, 4681). -/
def v0_387 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 48 ∧ verseTotal .Greek v0_387 = 4681 := ⟨rfl, rfl⟩

/-- Luke 8:37 (Pym 121, 18068). -/
def v0_388 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Rho, .Alpha, .Sigma, .Eta, .Nu, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 121 ∧ verseTotal .Greek v0_388 = 18068 := ⟨rfl, rfl⟩

/-- Luke 8:38 (Pym 74, 8539). -/
def v0_389 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Epsilon, .Iota, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Phi],
    [.Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 74 ∧ verseTotal .Greek v0_389 = 8539 := ⟨rfl, rfl⟩

/-- Luke 8:39 (Pym 106, 10980). -/
def v0_390 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Eta, .Gamma, .Omicron, .Upsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 106 ∧ verseTotal .Greek v0_390 = 10980 := ⟨rfl, rfl⟩

/-- Luke 8:40 (Pym 76, 10148). -/
def v0_391 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 76 ∧ verseTotal .Greek v0_391 = 10148 := ⟨rfl, rfl⟩

/-- Luke 8:41 (Pym 128, 15790). -/
def v0_392 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Iota, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 128 ∧ verseTotal .Greek v0_392 = 15790 := ⟨rfl, rfl⟩

/-- Luke 8:42 (Pym 94, 12546). -/
def v0_393 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Nu, .Omicron, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Pi, .Epsilon, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Nu, .Iota, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 94 ∧ verseTotal .Greek v0_393 = 12546 := ⟨rfl, rfl⟩

/-- Luke 8:43 (Pym 104, 11923). -/
def v0_394 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Rho, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Iota, .Alpha, .Tau, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Nu, .Alpha, .Lambda, .Omega, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 104 ∧ verseTotal .Greek v0_394 = 11923 := ⟨rfl, rfl⟩

/-- Luke 8:44 (Pym 87, 11784). -/
def v0_395 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Sigma, .Pi, .Epsilon, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Eta],
    [.Rho, .Upsilon, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 87 ∧ verseTotal .Greek v0_395 = 11784 := ⟨rfl, rfl⟩

/-- Luke 8:45 (Pym 102, 12037). -/
def v0_396 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Lambda, .Iota, .Beta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 102 ∧ verseTotal .Greek v0_396 = 12037 := ⟨rfl, rfl⟩

/-- Luke 8:46 (Pym 61, 7195). -/
def v0_397 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Upsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 61 ∧ verseTotal .Greek v0_397 = 7195 := ⟨rfl, rfl⟩

/-- Luke 8:47 (Pym 124, 14205). -/
def v0_398 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Theta, .Epsilon, .Nu],
    [.Tau, .Rho, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Iota, .Alpha, .Theta, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 124 ∧ verseTotal .Greek v0_398 = 14205 := ⟨rfl, rfl⟩

/-- Luke 8:48 (Pym 55, 6293). -/
def v0_399 : VerseOf .Greek := [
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
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 55 ∧ verseTotal .Greek v0_399 = 6293 := ⟨rfl, rfl⟩
