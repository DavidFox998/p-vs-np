/-!
# The Tapestry — NT 26-Jud, part 1 of 1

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


/-- Jude 1:1 (Pym 98, 12827). -/
def v0_0 : VerseOf .Greek := [
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 98 ∧ verseTotal .Greek v0_0 = 12827 := ⟨rfl, rfl⟩

/-- Jude 1:2 (Pym 36, 1755). -/
def v0_1 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Pi, .Lambda, .Eta, .Theta, .Upsilon, .Nu, .Theta, .Epsilon, .Iota, .Eta]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 36 ∧ verseTotal .Greek v0_1 = 1755 := ⟨rfl, rfl⟩

/-- Jude 1:3 (Pym 143, 14413). -/
def v0_2 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Eta, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 143 ∧ verseTotal .Greek v0_2 = 14413 := ⟨rfl, rfl⟩

/-- Jude 1:4 (Pym 170, 17101). -/
def v0_3 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Sigma, .Epsilon, .Delta, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 170 ∧ verseTotal .Greek v0_3 = 17101 := ⟨rfl, rfl⟩

/-- Jude 1:5 (Pym 110, 13497). -/
def v0_4 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Gamma, .Upsilon, .Pi, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 110 ∧ verseTotal .Greek v0_4 = 13497 := ⟨rfl, rfl⟩

/-- Jude 1:6 (Pym 125, 12113). -/
def v0_5 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Iota, .Pi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Eta, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Zeta, .Omicron, .Phi, .Omicron, .Nu],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 125 ∧ verseTotal .Greek v0_5 = 12113 := ⟨rfl, rfl⟩

/-- Jude 1:7 (Pym 145, 15183). -/
def v0_6 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Delta, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Omicron, .Mu, .Omicron, .Rho, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Kappa, .Epsilon, .Iota, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 145 ∧ verseTotal .Greek v0_6 = 15183 := ⟨rfl, rfl⟩

/-- Jude 1:8 (Pym 91, 8770). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu, .Upsilon, .Pi, .Nu, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Mu, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 91 ∧ verseTotal .Greek v0_7 = 8770 := ⟨rfl, rfl⟩

/-- Jude 1:9 (Pym 141, 15095). -/
def v0_8 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Chi, .Alpha, .Eta, .Lambda],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omega],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 141 ∧ verseTotal .Greek v0_8 = 15095 := ⟨rfl, rfl⟩

/-- Jude 1:10 (Pym 88, 11612). -/
def v0_9 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Phi, .Upsilon, .Sigma, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Lambda, .Omicron, .Gamma, .Alpha],
    [.Zeta, .Omega, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Theta, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 88 ∧ verseTotal .Greek v0_9 = 11612 := ⟨rfl, rfl⟩

/-- Jude 1:11 (Pym 100, 11403). -/
def v0_10 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Lambda, .Alpha, .Alpha, .Mu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Rho, .Epsilon],
    [.Alpha, .Pi, .Omega, .Lambda, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 100 ∧ verseTotal .Greek v0_10 = 11403 := ⟨rfl, rfl⟩

/-- Jude 1:12 (Pym 159, 18717). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Pi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Omega, .Chi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Phi, .Omicron, .Beta, .Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Alpha, .Iota],
    [.Alpha, .Nu, .Upsilon, .Delta, .Rho, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Alpha],
    [.Phi, .Theta, .Iota, .Nu, .Omicron, .Pi, .Omega, .Rho, .Iota, .Nu, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Alpha],
    [.Delta, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Rho, .Iota, .Zeta, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Alpha]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 159 ∧ verseTotal .Greek v0_11 = 18717 := ⟨rfl, rfl⟩

/-- Jude 1:13 (Pym 98, 12796). -/
def v0_12 : VerseOf .Greek := [
    [.Kappa, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Gamma, .Rho, .Iota, .Alpha],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Phi, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Zeta, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 98 ∧ verseTotal .Greek v0_12 = 12796 := ⟨rfl, rfl⟩

/-- Jude 1:14 (Pym 83, 9692). -/
def v0_13 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Epsilon, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Epsilon, .Nu, .Omega, .Chi],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Upsilon, .Rho, .Iota, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 83 ∧ verseTotal .Greek v0_13 = 9692 := ⟨rfl, rfl⟩

/-- Jude 1:15 (Pym 148, 19732). -/
def v0_14 : VerseOf .Greek := [
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Xi, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Eta, .Sigma, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 148 ∧ verseTotal .Greek v0_14 = 19732 := ⟨rfl, rfl⟩

/-- Jude 1:16 (Pym 121, 15283). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Psi, .Iota, .Mu, .Omicron, .Iota, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omicron, .Gamma, .Kappa, .Alpha],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Alpha],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 121 ∧ verseTotal .Greek v0_15 = 15283 := ⟨rfl, rfl⟩

/-- Jude 1:17 (Pym 88, 15011). -/
def v0_16 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 88 ∧ verseTotal .Greek v0_16 = 15011 := ⟨rfl, rfl⟩

/-- Jude 1:18 (Pym 88, 11354). -/
def v0_17 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Kappa, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Omega, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 88 ∧ verseTotal .Greek v0_17 = 11354 := ⟨rfl, rfl⟩

/-- Jude 1:19 (Pym 48, 5846). -/
def v0_18 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 48 ∧ verseTotal .Greek v0_18 = 5846 := ⟨rfl, rfl⟩

/-- Jude 1:20 (Pym 84, 10988). -/
def v0_19 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Iota, .Omega, .Tau, .Alpha, .Tau, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 84 ∧ verseTotal .Greek v0_19 = 10988 := ⟨rfl, rfl⟩

/-- Jude 1:21 (Pym 85, 12021). -/
def v0_20 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 85 ∧ verseTotal .Greek v0_20 = 12021 := ⟨rfl, rfl⟩

/-- Jude 1:22 (Pym 29, 2172). -/
def v0_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Alpha, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 29 ∧ verseTotal .Greek v0_21 = 2172 := ⟨rfl, rfl⟩

/-- Jude 1:23 (Pym 89, 12214). -/
def v0_22 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Iota, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 89 ∧ verseTotal .Greek v0_22 = 12214 := ⟨rfl, rfl⟩

/-- Jude 1:24 (Pym 84, 11718). -/
def v0_23 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omega],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Tau, .Alpha, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Lambda, .Lambda, .Iota, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 84 ∧ verseTotal .Greek v0_23 = 11718 := ⟨rfl, rfl⟩

/-- Jude 1:25 (Pym 125, 18673). -/
def v0_24 : VerseOf .Greek := [
    [.Mu, .Omicron, .Nu, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 125 ∧ verseTotal .Greek v0_24 = 18673 := ⟨rfl, rfl⟩
