/-!
# The Tapestry — NT 07-1Co, part 2 of 2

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


/-- 1 Corinthians 15:46 (Pym 56, 7406). -/
def v1_0 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 56 ∧ verseTotal .Greek v1_0 = 7406 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:47 (Pym 52, 7756). -/
def v1_1 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Gamma, .Eta, .SigmaFinal],
    [.Chi, .Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 52 ∧ verseTotal .Greek v1_1 = 7756 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:48 (Pym 71, 7085). -/
def v1_2 : VerseOf .Greek := [
    [.Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Chi, .Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Chi, .Omicron, .Iota, .Kappa, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 71 ∧ verseTotal .Greek v1_2 = 7085 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:49 (Pym 70, 8032). -/
def v1_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Omicron, .Rho, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Rho, .Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 70 ∧ verseTotal .Greek v1_3 = 8032 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:50 (Pym 98, 8587). -/
def v1_4 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Eta, .Mu, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Epsilon, .Iota]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 98 ∧ verseTotal .Greek v1_4 = 8587 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:51 (Pym 62, 5639). -/
def v1_5 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 62 ∧ verseTotal .Greek v1_5 = 5639 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:52 (Pym 101, 7903). -/
def v1_6 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Tau, .Omicron, .Mu, .Omega],
    [.Epsilon, .Nu],
    [.Rho, .Iota, .Pi, .Eta],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Iota],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 101 ∧ verseTotal .Greek v1_6 = 7903 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:53 (Pym 74, 7646). -/
def v1_7 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Nu, .Eta, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Theta, .Alpha, .Nu, .Alpha, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 74 ∧ verseTotal .Greek v1_7 = 7646 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:54 (Pym 127, 12195). -/
def v1_8 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Nu, .Eta, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Theta, .Alpha, .Nu, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Pi, .Omicron, .Theta, .Eta],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Iota, .Kappa, .Omicron, .SigmaFinal]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 127 ∧ verseTotal .Greek v1_8 = 12195 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:55 (Pym 40, 4857). -/
def v1_9 : VerseOf .Greek := [
    [.Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Kappa, .Epsilon, .Nu, .Tau, .Rho, .Omicron, .Nu]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 40 ∧ verseTotal .Greek v1_9 = 4857 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:56 (Pym 56, 5419). -/
def v1_10 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Epsilon, .Nu, .Tau, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Eta],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 56 ∧ verseTotal .Greek v1_10 = 5419 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:57 (Pym 60, 10261). -/
def v1_11 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 60 ∧ verseTotal .Greek v1_11 = 10261 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:58 (Pym 125, 16028). -/
def v1_12 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Delta, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Mu, .Epsilon, .Tau, .Alpha, .Kappa, .Iota, .Nu, .Eta, .Tau, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 125 ∧ verseTotal .Greek v1_12 = 16028 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:1 (Pym 90, 10173). -/
def v1_13 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Xi, .Alpha],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 90 ∧ verseTotal .Greek v1_13 = 10173 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:2 (Pym 97, 13609). -/
def v1_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota, .Theta, .Epsilon, .Tau, .Omega],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Zeta, .Omega, .Nu],
    [.Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Omicron, .Delta, .Omega, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 97 ∧ verseTotal .Greek v1_14 = 13609 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:3 (Pym 91, 11546). -/
def v1_15 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omega, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Eta, .Tau, .Epsilon],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Alpha, .Pi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 91 ∧ verseTotal .Greek v1_15 = 11546 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:4 (Pym 46, 4041). -/
def v1_16 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Mu, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 46 ∧ verseTotal .Greek v1_16 = 4041 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:5 (Pym 61, 4586). -/
def v1_17 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Epsilon, .Lambda, .Theta, .Omega],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 61 ∧ verseTotal .Greek v1_17 = 4586 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:6 (Pym 72, 9655). -/
def v1_18 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Chi, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Epsilon, .Nu, .Omega],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .Mu, .Alpha, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Psi, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 72 ∧ verseTotal .Greek v1_18 = 9655 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:7 (Pym 84, 9432). -/
def v1_19 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Delta, .Omega],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Psi, .Eta]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 84 ∧ verseTotal .Greek v1_19 = 9432 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:8 (Pym 33, 5318). -/
def v1_20 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Nu, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Sigma, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 33 ∧ verseTotal .Greek v1_20 = 5318 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:9 (Pym 54, 3029). -/
def v1_21 : VerseOf .Greek := [
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Omega, .Gamma, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 54 ∧ verseTotal .Greek v1_21 = 3029 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:10 (Pym 79, 8308). -/
def v1_22 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Phi, .Omicron, .Beta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 79 ∧ verseTotal .Greek v1_22 = 8308 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:11 (Pym 92, 10335). -/
def v1_23 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Sigma, .Eta],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 92 ∧ verseTotal .Greek v1_23 = 10335 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:12 (Pym 125, 13414). -/
def v1_24 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Alpha, .Iota, .Rho, .Eta, .Sigma, .Eta]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 125 ∧ verseTotal .Greek v1_24 = 13414 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:13 (Pym 48, 3917). -/
def v1_25 : VerseOf .Greek := [
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 48 ∧ verseTotal .Greek v1_25 = 3917 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:14 (Pym 23, 2947). -/
def v1_26 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 23 ∧ verseTotal .Greek v1_26 = 2947 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:15 (Pym 104, 10454). -/
def v1_27 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Alpha, .Xi, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 104 ∧ verseTotal .Greek v1_27 = 10454 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:16 (Pym 67, 8761). -/
def v1_28 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Iota]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 67 ∧ verseTotal .Greek v1_28 = 8761 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:17 (Pym 88, 12216). -/
def v1_29 : VerseOf .Greek := [
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omicron, .Rho, .Tau, .Omicron, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Chi, .Alpha, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 88 ∧ verseTotal .Greek v1_29 = 12216 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:18 (Pym 61, 8492). -/
def v1_30 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Pi, .Alpha, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 61 ∧ verseTotal .Greek v1_30 = 8492 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:19 (Pym 99, 9876). -/
def v1_31 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Kappa, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Iota, .Sigma, .Kappa, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 99 ∧ verseTotal .Greek v1_31 = 9876 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:20 (Pym 60, 5931). -/
def v1_32 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 60 ∧ verseTotal .Greek v1_32 = 5931 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:21 (Pym 25, 2929). -/
def v1_33 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 25 ∧ verseTotal .Greek v1_33 = 2929 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:22 (Pym 39, 4038). -/
def v1_34 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Mu, .Alpha, .Rho, .Alpha, .Nu, .Alpha],
    [.Theta, .Alpha]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 39 ∧ verseTotal .Greek v1_34 = 4038 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:23 (Pym 27, 4721). -/
def v1_35 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 27 ∧ verseTotal .Greek v1_35 = 4721 := ⟨rfl, rfl⟩

/-- 1 Corinthians 16:24 (Pym 36, 6281). -/
def v1_36 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 36 ∧ verseTotal .Greek v1_36 = 6281 := ⟨rfl, rfl⟩
