/-!
# The Tapestry — NT 07-1Co, part 1 of 2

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


/-- 1 Corinthians 1:1 (Pym 68, 8343). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 68 ∧ verseTotal .Greek v0_0 = 8343 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:2 (Pym 150, 20663). -/
def v0_1 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Rho, .Iota, .Nu, .Theta, .Omega],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 150 ∧ verseTotal .Greek v0_1 = 20663 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:3 (Pym 56, 7306). -/
def v0_2 : VerseOf .Greek := [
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
theorem v0_2_pair : verseCount .Greek v0_2 = 56 ∧ verseTotal .Greek v0_2 = 7306 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:4 (Pym 76, 13676). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 76 ∧ verseTotal .Greek v0_3 = 13676 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:5 (Pym 52, 6636). -/
def v0_4 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 52 ∧ verseTotal .Greek v0_4 = 6636 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:6 (Pym 41, 6318). -/
def v0_5 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 41 ∧ verseTotal .Greek v0_5 = 6318 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:7 (Pym 90, 12974). -/
def v0_6 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 90 ∧ verseTotal .Greek v0_6 = 12974 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:8 (Pym 72, 10627). -/
def v0_7 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 72 ∧ verseTotal .Greek v0_7 = 10627 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:9 (Pym 72, 11216). -/
def v0_8 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 72 ∧ verseTotal .Greek v0_8 = 11216 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:10 (Pym 146, 19334). -/
def v0_9 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Eta, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Eta, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Nu, .Omega, .Mu, .Eta]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 146 ∧ verseTotal .Greek v0_9 = 19334 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:11 (Pym 62, 7845). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Eta, .Lambda, .Omega, .Theta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Chi, .Lambda, .Omicron, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 62 ∧ verseTotal .Greek v0_10 = 7845 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:12 (Pym 78, 12126). -/
def v0_11 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Eta, .Phi, .Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 78 ∧ verseTotal .Greek v0_11 = 12126 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:13 (Pym 71, 9513). -/
def v0_12 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 71 ∧ verseTotal .Greek v0_12 = 9513 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:14 (Pym 49, 5973). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Sigma, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 49 ∧ verseTotal .Greek v0_13 = 5973 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:15 (Pym 40, 3003). -/
def v0_14 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 40 ∧ verseTotal .Greek v0_14 = 3003 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:16 (Pym 60, 4377). -/
def v0_15 : VerseOf .Greek := [
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 60 ∧ verseTotal .Greek v0_15 = 4377 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:17 (Pym 95, 10692). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Epsilon, .Nu, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 95 ∧ verseTotal .Greek v0_16 = 10692 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:18 (Pym 85, 9938). -/
def v0_17 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omega, .Rho, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 85 ∧ verseTotal .Greek v0_17 = 9938 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:19 (Pym 64, 11129). -/
def v0_18 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Omicron, .Phi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Theta, .Epsilon, .Tau, .Eta, .Sigma, .Omega]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 64 ∧ verseTotal .Greek v0_18 = 11129 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:20 (Pym 83, 13896). -/
def v0_19 : VerseOf .Greek := [
    [.Pi, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Zeta, .Eta, .Tau, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Epsilon, .Mu, .Omega, .Rho, .Alpha, .Nu, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 83 ∧ verseTotal .Greek v0_19 = 13896 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:21 (Pym 117, 15189). -/
def v0_20 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Omega, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 117 ∧ verseTotal .Greek v0_20 = 15189 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:22 (Pym 55, 4258). -/
def v0_21 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Epsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 55 ∧ verseTotal .Greek v0_21 = 4258 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:23 (Pym 72, 7351). -/
def v0_22 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Omega, .Rho, .Iota, .Alpha, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 72 ∧ verseTotal .Greek v0_22 = 7351 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:24 (Pym 71, 7367). -/
def v0_23 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 71 ∧ verseTotal .Greek v0_23 = 7367 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:25 (Pym 83, 15834). -/
def v0_24 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Omega, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Phi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 83 ∧ verseTotal .Greek v0_24 = 15834 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:26 (Pym 86, 8784). -/
def v0_25 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Sigma, .Omicron, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 86 ∧ verseTotal .Greek v0_25 = 8784 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:27 (Pym 111, 14153). -/
def v0_26 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Omega, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Alpha]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 111 ∧ verseTotal .Greek v0_26 = 14153 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:28 (Pym 76, 6088). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Gamma, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Eta]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 76 ∧ verseTotal .Greek v0_27 = 6088 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:29 (Pym 38, 5708). -/
def v0_28 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 38 ∧ verseTotal .Greek v0_28 = 5708 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:30 (Pym 93, 10901). -/
def v0_29 : VerseOf .Greek := [
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 93 ∧ verseTotal .Greek v0_29 = 10901 := ⟨rfl, rfl⟩

/-- 1 Corinthians 1:31 (Pym 43, 7266). -/
def v0_30 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Omega]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 43 ∧ verseTotal .Greek v0_30 = 7266 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:1 (Pym 87, 11409). -/
def v0_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Omicron, .Chi, .Eta, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 87 ∧ verseTotal .Greek v0_31 = 11409 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:2 (Pym 64, 7083). -/
def v0_32 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 64 ∧ verseTotal .Greek v0_32 = 7083 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:3 (Pym 54, 6346). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Rho, .Omicron, .Mu, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 54 ∧ verseTotal .Greek v0_33 = 6346 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:4 (Pym 78, 7215). -/
def v0_34 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 78 ∧ verseTotal .Greek v0_34 = 7215 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:5 (Pym 48, 6051). -/
def v0_35 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 48 ∧ verseTotal .Greek v0_35 = 6051 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:6 (Pym 101, 17513). -/
def v0_36 : VerseOf .Greek := [
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 101 ∧ verseTotal .Greek v0_36 = 17513 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:7 (Pym 89, 11399). -/
def v0_37 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 89 ∧ verseTotal .Greek v0_37 = 11399 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:8 (Pym 85, 13988). -/
def v0_38 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 85 ∧ verseTotal .Greek v0_38 = 13988 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:9 (Pym 114, 11257). -/
def v0_39 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Alpha],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Omicron, .Sigma, .Alpha],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 114 ∧ verseTotal .Greek v0_39 = 11257 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:10 (Pym 75, 7434). -/
def v0_40 : VerseOf .Greek := [
    [.Eta, .Mu, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Rho, .Alpha, .Upsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Theta, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 75 ∧ verseTotal .Greek v0_40 = 7434 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:11 (Pym 112, 17680). -/
def v0_41 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 112 ∧ verseTotal .Greek v0_41 = 17680 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:12 (Pym 93, 10582). -/
def v0_42 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 93 ∧ verseTotal .Greek v0_42 = 10582 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:13 (Pym 105, 9876). -/
def v0_43 : VerseOf .Greek := [
    [.Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 105 ∧ verseTotal .Greek v0_43 = 9876 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:14 (Pym 107, 16321). -/
def v0_44 : VerseOf .Greek := [
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Mu, .Omega, .Rho, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 107 ∧ verseTotal .Greek v0_44 = 16321 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:15 (Pym 57, 5042). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 57 ∧ verseTotal .Greek v0_45 = 5042 := ⟨rfl, rfl⟩

/-- 1 Corinthians 2:16 (Pym 61, 8295). -/
def v0_46 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 61 ∧ verseTotal .Greek v0_46 = 8295 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:1 (Pym 78, 10652). -/
def v0_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 78 ∧ verseTotal .Greek v0_47 = 10652 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:2 (Pym 57, 6907). -/
def v0_48 : VerseOf .Greek := [
    [.Gamma, .Alpha, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Alpha],
    [.Omicron, .Upsilon],
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Tau, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 57 ∧ verseTotal .Greek v0_48 = 6907 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:3 (Pym 85, 7730). -/
def v0_49 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 85 ∧ verseTotal .Greek v0_49 = 7730 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:4 (Pym 62, 7658). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 62 ∧ verseTotal .Greek v0_50 = 7658 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:5 (Pym 79, 10987). -/
def v0_51 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota],
    [.Delta, .Iota],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 79 ∧ verseTotal .Greek v0_51 = 10987 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:6 (Pym 42, 5540). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 42 ∧ verseTotal .Greek v0_52 = 5540 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:7 (Pym 50, 9419). -/
def v0_53 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron],
    [.Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Omicron, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 50 ∧ verseTotal .Greek v0_53 = 9419 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:8 (Pym 76, 8300). -/
def v0_54 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Nu]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 76 ∧ verseTotal .Greek v0_54 = 8300 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:9 (Pym 48, 4537). -/
def v0_55 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Iota, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 48 ∧ verseTotal .Greek v0_55 = 4537 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:10 (Pym 111, 12225). -/
def v0_56 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Tau, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Omega],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 111 ∧ verseTotal .Greek v0_56 = 12225 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:11 (Pym 70, 6099). -/
def v0_57 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 70 ∧ verseTotal .Greek v0_57 = 6099 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:12 (Pym 75, 7376). -/
def v0_58 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Xi, .Upsilon, .Lambda, .Alpha],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 75 ∧ verseTotal .Greek v0_58 = 7376 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:13 (Pym 114, 11219). -/
def v0_59 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Delta, .Eta, .Lambda, .Omega, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 114 ∧ verseTotal .Greek v0_59 = 11219 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:14 (Pym 47, 3528). -/
def v0_60 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 47 ∧ verseTotal .Greek v0_60 = 3528 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:15 (Pym 71, 9665). -/
def v0_61 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 71 ∧ verseTotal .Greek v0_61 = 9665 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:16 (Pym 53, 5476). -/
def v0_62 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 53 ∧ verseTotal .Greek v0_62 = 5476 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:17 (Pym 84, 9590). -/
def v0_63 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Phi, .Theta, .Epsilon, .Iota, .Rho, .Epsilon, .Iota],
    [.Phi, .Theta, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 84 ∧ verseTotal .Greek v0_63 = 9590 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:18 (Pym 88, 12602). -/
def v0_64 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Alpha, .Pi, .Alpha, .Tau, .Alpha, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 88 ∧ verseTotal .Greek v0_64 = 12602 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:19 (Pym 95, 14271). -/
def v0_65 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Omega, .Rho, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Delta, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 95 ∧ verseTotal .Greek v0_65 = 14271 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:20 (Pym 61, 7965). -/
def v0_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Omicron, .Phi, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 61 ∧ verseTotal .Greek v0_66 = 7965 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:21 (Pym 46, 7369). -/
def v0_67 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 46 ∧ verseTotal .Greek v0_67 = 7369 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:22 (Pym 91, 11236). -/
def v0_68 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Eta, .Phi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Zeta, .Omega, .Eta],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 91 ∧ verseTotal .Greek v0_68 = 11236 := ⟨rfl, rfl⟩

/-- 1 Corinthians 3:23 (Pym 27, 4317). -/
def v0_69 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 27 ∧ verseTotal .Greek v0_69 = 4317 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:1 (Pym 69, 11660). -/
def v0_70 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 69 ∧ verseTotal .Greek v0_70 = 11660 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:2 (Pym 51, 4963). -/
def v0_71 : VerseOf .Greek := [
    [.Omega, .Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Theta, .Eta]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 51 ∧ verseTotal .Greek v0_71 = 4963 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:3 (Pym 82, 10080). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Theta, .Omega],
    [.Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omega]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 82 ∧ verseTotal .Greek v0_72 = 10080 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:4 (Pym 70, 8866). -/
def v0_73 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Iota, .Delta, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Mu, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 70 ∧ verseTotal .Greek v0_73 = 8866 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:5 (Pym 141, 19886). -/
def v0_74 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Upsilon],
    [.Tau, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 141 ∧ verseTotal .Greek v0_74 = 19886 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:6 (Pym 127, 14033). -/
def v0_75 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Sigma, .Chi, .Eta, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Phi, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 127 ∧ verseTotal .Greek v0_75 = 14033 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:7 (Pym 68, 6743). -/
def v0_76 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 68 ∧ verseTotal .Greek v0_76 = 6743 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:8 (Pym 107, 11472). -/
def v0_77 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Rho, .Epsilon, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Gamma, .Epsilon],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Upsilon, .Mu, .Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 107 ∧ verseTotal .Greek v0_77 = 11472 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:9 (Pym 111, 13156). -/
def v0_78 : VerseOf .Greek := [
    [.Delta, .Omicron, .Kappa, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Alpha, .Nu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Theta, .Epsilon, .Alpha, .Tau, .Rho, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 111 ∧ verseTotal .Greek v0_78 = 13156 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:10 (Pym 95, 10631). -/
def v0_79 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Omega, .Rho, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Omicron, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Tau, .Iota, .Mu, .Omicron, .Iota]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 95 ∧ verseTotal .Greek v0_79 = 10631 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:11 (Pym 79, 9038). -/
def v0_80 : VerseOf .Greek := [
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Psi, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Mu, .Nu, .Iota, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Phi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 79 ∧ verseTotal .Greek v0_80 = 9038 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:12 (Pym 80, 7040). -/
def v0_81 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 80 ∧ verseTotal .Greek v0_81 = 7040 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:13 (Pym 80, 9657). -/
def v0_82 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Psi, .Eta, .Mu, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 80 ∧ verseTotal .Greek v0_82 = 9657 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:14 (Pym 53, 8952). -/
def v0_83 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Tau, .Rho, .Epsilon, .Pi, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Alpha],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 53 ∧ verseTotal .Greek v0_83 = 8952 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:15 (Pym 103, 14373). -/
def v0_84 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 103 ∧ verseTotal .Greek v0_84 = 14373 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:16 (Pym 32, 3395). -/
def v0_85 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 32 ∧ verseTotal .Greek v0_85 = 3395 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:17 (Pym 142, 18013). -/
def v0_86 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 142 ∧ verseTotal .Greek v0_86 = 18013 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:18 (Pym 42, 6746). -/
def v0_87 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Sigma, .Iota, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 42 ∧ verseTotal .Greek v0_87 = 6746 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:19 (Pym 91, 12336). -/
def v0_88 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Phi, .Upsilon, .Sigma, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 91 ∧ verseTotal .Greek v0_88 = 12336 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:20 (Pym 39, 3679). -/
def v0_89 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 39 ∧ verseTotal .Greek v0_89 = 3679 := ⟨rfl, rfl⟩

/-- 1 Corinthians 4:21 (Pym 54, 6367). -/
def v0_90 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Rho, .Alpha, .Beta, .Delta, .Omega],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Epsilon],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 54 ∧ verseTotal .Greek v0_90 = 6367 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:1 (Pym 92, 10517). -/
def v0_91 : VerseOf .Greek := [
    [.Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 92 ∧ verseTotal .Greek v0_91 = 10517 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:2 (Pym 85, 9947). -/
def v0_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Phi, .Upsilon, .Sigma, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 85 ∧ verseTotal .Greek v0_92 = 9947 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:3 (Pym 82, 13818). -/
def v0_93 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Kappa, .Alpha],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 82 ∧ verseTotal .Greek v0_93 = 13818 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:4 (Pym 93, 16093). -/
def v0_94 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 93 ∧ verseTotal .Greek v0_94 = 16093 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:5 (Pym 81, 10019). -/
def v0_95 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Epsilon, .Theta, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Sigma, .Omega, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 81 ∧ verseTotal .Greek v0_95 = 10019 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:6 (Pym 58, 7416). -/
def v0_96 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Alpha],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Upsilon, .Rho, .Alpha, .Mu, .Alpha],
    [.Zeta, .Upsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 58 ∧ verseTotal .Greek v0_96 = 7416 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:7 (Pym 85, 9644). -/
def v0_97 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Zeta, .Upsilon, .Mu, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Tau, .Epsilon],
    [.Nu, .Epsilon, .Omicron, .Nu],
    [.Phi, .Upsilon, .Rho, .Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Tau, .Upsilon, .Theta, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 85 ∧ verseTotal .Greek v0_97 = 9644 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:8 (Pym 90, 6323). -/
def v0_98 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Omicron, .Rho, .Tau, .Alpha, .Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Zeta, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Lambda, .Iota, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 90 ∧ verseTotal .Greek v0_98 = 6323 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:9 (Pym 46, 4429). -/
def v0_99 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Mu, .Iota, .Gamma, .Nu, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 46 ∧ verseTotal .Greek v0_99 = 4429 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:10 (Pym 108, 13058). -/
def v0_100 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Xi, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 108 ∧ verseTotal .Greek v0_100 = 13058 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:11 (Pym 134, 14051). -/
def v0_101 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Mu, .Iota, .Gamma, .Nu, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Eta, .SigmaFinal],
    [.Eta],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Eta],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Rho, .Pi, .Alpha, .Xi],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 134 ∧ verseTotal .Greek v0_101 = 14051 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:12 (Pym 45, 6814). -/
def v0_102 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 45 ∧ verseTotal .Greek v0_102 = 6814 := ⟨rfl, rfl⟩

/-- 1 Corinthians 5:13 (Pym 48, 6619). -/
def v0_103 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Omega],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Xi, .Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 48 ∧ verseTotal .Greek v0_103 = 6619 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:1 (Pym 74, 11076). -/
def v0_104 : VerseOf .Greek := [
    [.Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 74 ∧ verseTotal .Greek v0_104 = 11076 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:2 (Pym 93, 9095). -/
def v0_105 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Xi, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 93 ∧ verseTotal .Greek v0_105 = 9095 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:3 (Pym 42, 4226). -/
def v0_106 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Eta, .Tau, .Iota, .Gamma, .Epsilon],
    [.Beta, .Iota, .Omega, .Tau, .Iota, .Kappa, .Alpha]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 42 ∧ verseTotal .Greek v0_106 = 4226 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:4 (Pym 74, 8377). -/
def v0_107 : VerseOf .Greek := [
    [.Beta, .Iota, .Omega, .Tau, .Iota, .Kappa, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 74 ∧ verseTotal .Greek v0_107 = 8377 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:5 (Pym 91, 11882). -/
def v0_108 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Rho, .Omicron, .Pi, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 91 ∧ verseTotal .Greek v0_108 = 11882 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:6 (Pym 48, 5431). -/
def v0_109 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 48 ∧ verseTotal .Greek v0_109 = 5431 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:7 (Pym 103, 11335). -/
def v0_110 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Eta, .Tau, .Tau, .Eta, .Mu, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 103 ∧ verseTotal .Greek v0_110 = 11335 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:8 (Pym 47, 4560). -/
def v0_111 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 47 ∧ verseTotal .Greek v0_111 = 4560 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:9 (Pym 122, 11821). -/
def v0_112 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota, .Chi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Alpha, .Kappa, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu, .Omicron, .Kappa, .Omicron, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 122 ∧ verseTotal .Greek v0_112 = 11821 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:10 (Pym 82, 8184). -/
def v0_113 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Epsilon, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 82 ∧ verseTotal .Greek v0_113 = 8184 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:11 (Pym 110, 13192). -/
def v0_114 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 110 ∧ verseTotal .Greek v0_114 = 13192 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:12 (Pym 80, 8410). -/
def v0_115 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 80 ∧ verseTotal .Greek v0_115 = 8410 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:13 (Pym 121, 15449). -/
def v0_116 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 121 ∧ verseTotal .Greek v0_116 = 15449 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:14 (Pym 60, 5312). -/
def v0_117 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Gamma, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 60 ∧ verseTotal .Greek v0_117 = 5312 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:15 (Pym 88, 12492). -/
def v0_118 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Pi, .Omicron, .Rho, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Iota, .Tau, .Omicron]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 88 ∧ verseTotal .Greek v0_118 = 12492 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:16 (Pym 74, 7630). -/
def v0_119 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 74 ∧ verseTotal .Greek v0_119 = 7630 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:17 (Pym 33, 5020). -/
def v0_120 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 33 ∧ verseTotal .Greek v0_120 = 5020 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:18 (Pym 101, 11829). -/
def v0_121 : VerseOf .Greek := [
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Mu, .Alpha],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 101 ∧ verseTotal .Greek v0_121 = 11829 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:19 (Pym 85, 12417). -/
def v0_122 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 85 ∧ verseTotal .Greek v0_122 = 12417 := ⟨rfl, rfl⟩

/-- 1 Corinthians 6:20 (Pym 49, 6369). -/
def v0_123 : VerseOf .Greek := [
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Delta, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 49 ∧ verseTotal .Greek v0_123 = 6369 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:1 (Pym 46, 5588). -/
def v0_124 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Omega, .Nu],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 46 ∧ verseTotal .Greek v0_124 = 5588 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:2 (Pym 71, 8561). -/
def v0_125 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Omega]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 71 ∧ verseTotal .Greek v0_125 = 8561 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:3 (Pym 56, 6365). -/
def v0_126 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Iota, .Delta, .Omicron, .Tau, .Omega],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 56 ∧ verseTotal .Greek v0_126 = 6365 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:4 (Pym 95, 11016). -/
def v0_127 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 95 ∧ verseTotal .Greek v0_127 = 11016 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:5 (Pym 133, 14330). -/
def v0_128 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta, .Tau, .Iota],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Chi, .Omicron, .Lambda, .Alpha, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Eta, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Eta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Rho, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 133 ∧ verseTotal .Greek v0_128 = 14330 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:6 (Pym 37, 5111). -/
def v0_129 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 37 ∧ verseTotal .Greek v0_129 = 5111 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:7 (Pym 88, 12035). -/
def v0_130 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Kappa],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 88 ∧ verseTotal .Greek v0_130 = 12035 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:8 (Pym 58, 7410). -/
def v0_131 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Eta, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 58 ∧ verseTotal .Greek v0_131 = 7410 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:9 (Pym 64, 6448). -/
def v0_132 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Rho, .Epsilon, .Iota, .Tau, .Tau, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Upsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 64 ∧ verseTotal .Greek v0_132 = 6448 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:10 (Pym 72, 7179). -/
def v0_133 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Alpha, .Mu, .Eta, .Kappa, .Omicron, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 72 ∧ verseTotal .Greek v0_133 = 7179 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:11 (Pym 70, 7402). -/
def v0_134 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 70 ∧ verseTotal .Greek v0_134 = 7402 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:12 (Pym 104, 13804). -/
def v0_135 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 104 ∧ verseTotal .Greek v0_135 = 13804 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:13 (Pym 76, 8398). -/
def v0_136 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 76 ∧ verseTotal .Greek v0_136 = 8398 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:14 (Pym 114, 11307). -/
def v0_137 : VerseOf .Greek := [
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 114 ∧ verseTotal .Greek v0_137 = 11307 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:15 (Pym 100, 11928). -/
def v0_138 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Eta],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Kappa, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 100 ∧ verseTotal .Greek v0_138 = 11928 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:16 (Pym 61, 6201). -/
def v0_139 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Tau, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Rho],
    [.Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 61 ∧ verseTotal .Greek v0_139 = 6201 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:17 (Pym 106, 13493). -/
def v0_140 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 106 ∧ verseTotal .Greek v0_140 = 13493 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:18 (Pym 71, 6951). -/
def v0_141 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Tau, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Epsilon, .Mu, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 71 ∧ verseTotal .Greek v0_141 = 6951 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:19 (Pym 65, 6629). -/
def v0_142 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 65 ∧ verseTotal .Greek v0_142 = 6629 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:20 (Pym 37, 3784). -/
def v0_143 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Omega]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 37 ∧ verseTotal .Greek v0_143 = 3784 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:21 (Pym 68, 5582). -/
def v0_144 : VerseOf .Greek := [
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Mu, .Eta],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 68 ∧ verseTotal .Greek v0_144 = 5582 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:22 (Pym 87, 10470). -/
def v0_145 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 87 ∧ verseTotal .Greek v0_145 = 10470 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:23 (Pym 38, 4066). -/
def v0_146 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Eta, .SigmaFinal],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 38 ∧ verseTotal .Greek v0_146 = 4066 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:24 (Pym 43, 6472). -/
def v0_147 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 43 ∧ verseTotal .Greek v0_147 = 6472 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:25 (Pym 82, 11531). -/
def v0_148 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Omega, .SigmaFinal],
    [.Eta, .Lambda, .Epsilon, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 82 ∧ verseTotal .Greek v0_148 = 11531 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:26 (Pym 76, 10778). -/
def v0_149 : VerseOf .Greek := [
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 76 ∧ verseTotal .Greek v0_149 = 10778 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:27 (Pym 58, 4235). -/
def v0_150 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Delta, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Mu, .Eta],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Lambda, .Upsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 58 ∧ verseTotal .Greek v0_150 = 4235 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:28 (Pym 103, 10832). -/
def v0_151 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Eta, .Mu, .Eta],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Epsilon, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Phi, .Epsilon, .Iota, .Delta, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 103 ∧ verseTotal .Greek v0_151 = 10832 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:29 (Pym 89, 11019). -/
def v0_152 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Eta, .Mu, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 89 ∧ verseTotal .Greek v0_152 = 11019 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:30 (Pym 84, 9879). -/
def v0_153 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 84 ∧ verseTotal .Greek v0_153 = 9879 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:31 (Pym 70, 10334). -/
def v0_154 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Chi, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Chi, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Sigma, .Chi, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 70 ∧ verseTotal .Greek v0_154 = 10334 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:32 (Pym 65, 9012). -/
def v0_155 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_155_pair : verseCount .Greek v0_155 = 65 ∧ verseTotal .Greek v0_155 = 9012 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:33 (Pym 45, 4845). -/
def v0_156 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota]
  ]
theorem v0_156_pair : verseCount .Greek v0_156 = 45 ∧ verseTotal .Greek v0_156 = 4845 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:34 (Pym 134, 14266). -/
def v0_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota]
  ]
theorem v0_157_pair : verseCount .Greek v0_157 = 134 ∧ verseTotal .Greek v0_157 = 14266 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:35 (Pym 107, 18037). -/
def v0_158 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omicron, .Rho, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Chi],
    [.Iota, .Nu, .Alpha],
    [.Beta, .Rho, .Omicron, .Chi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Lambda, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Pi, .Alpha, .Rho, .Epsilon, .Delta, .Rho, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Pi, .Alpha, .Sigma, .Tau, .Omega, .SigmaFinal]
  ]
theorem v0_158_pair : verseCount .Greek v0_158 = 107 ∧ verseTotal .Greek v0_158 = 18037 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:36 (Pym 114, 11840). -/
def v0_159 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Kappa, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Omega],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Mu, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v0_159_pair : verseCount .Greek v0_159 = 114 ∧ verseTotal .Greek v0_159 = 11840 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:37 (Pym 146, 13841). -/
def v0_160 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_160_pair : verseCount .Greek v0_160 = 146 ∧ verseTotal .Greek v0_160 = 13841 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:38 (Pym 70, 7540). -/
def v0_161 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Theta, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Eta],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omega, .Nu],
    [.Kappa, .Rho, .Epsilon, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_161_pair : verseCount .Greek v0_161 = 70 ∧ verseTotal .Greek v0_161 = 7540 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:39 (Pym 92, 8011). -/
def v0_162 : VerseOf .Greek := [
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Omicron, .Sigma, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Zeta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_162_pair : verseCount .Greek v0_162 = 92 ∧ verseTotal .Greek v0_162 = 8011 := ⟨rfl, rfl⟩

/-- 1 Corinthians 7:40 (Pym 73, 9082). -/
def v0_163 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Gamma, .Nu, .Omega, .Mu, .Eta, .Nu],
    [.Delta, .Omicron, .Kappa, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_163_pair : verseCount .Greek v0_163 = 73 ∧ verseTotal .Greek v0_163 = 9082 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:1 (Pym 78, 9781). -/
def v0_164 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota]
  ]
theorem v0_164_pair : verseCount .Greek v0_164 = 78 ∧ verseTotal .Greek v0_164 = 9781 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:2 (Pym 43, 6059). -/
def v0_165 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota]
  ]
theorem v0_165_pair : verseCount .Greek v0_165 = 43 ∧ verseTotal .Greek v0_165 = 6059 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:3 (Pym 39, 5234). -/
def v0_166 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_166_pair : verseCount .Greek v0_166 = 39 ∧ verseTotal .Greek v0_166 = 5234 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:4 (Pym 83, 11863). -/
def v0_167 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_167_pair : verseCount .Greek v0_167 = 83 ∧ verseTotal .Greek v0_167 = 11863 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:5 (Pym 86, 6184). -/
def v0_168 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota]
  ]
theorem v0_168_pair : verseCount .Greek v0_168 = 86 ∧ verseTotal .Greek v0_168 = 6184 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:6 (Pym 98, 9935). -/
def v0_169 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_169_pair : verseCount .Greek v0_169 = 98 ∧ verseTotal .Greek v0_169 = 9935 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:7 (Pym 115, 15717). -/
def v0_170 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Alpha],
    [.Mu, .Omicron, .Lambda, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_170_pair : verseCount .Greek v0_170 = 115 ∧ verseTotal .Greek v0_170 = 15717 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:8 (Pym 84, 11797). -/
def v0_171 : VerseOf .Greek := [
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Phi, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_171_pair : verseCount .Greek v0_171 = 84 ∧ verseTotal .Greek v0_171 = 11797 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:9 (Pym 59, 6425). -/
def v0_172 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Mu, .Mu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_172_pair : verseCount .Greek v0_172 = 59 ∧ verseTotal .Greek v0_172 = 6425 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:10 (Pym 123, 14347). -/
def v0_173 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Eta],
    [.Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Epsilon, .Iota, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v0_173_pair : verseCount .Greek v0_173 = 123 ∧ verseTotal .Greek v0_173 = 14347 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:11 (Pym 59, 6545). -/
def v0_174 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Eta],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v0_174_pair : verseCount .Greek v0_174 = 59 ∧ verseTotal .Greek v0_174 = 6545 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:12 (Pym 94, 13208). -/
def v0_175 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Pi, .Tau, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_175_pair : verseCount .Greek v0_175 = 94 ∧ verseTotal .Greek v0_175 = 13208 := ⟨rfl, rfl⟩

/-- 1 Corinthians 8:13 (Pym 88, 9615). -/
def v0_176 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Iota],
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Alpha, .Gamma, .Omega],
    [.Kappa, .Rho, .Epsilon, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Omega]
  ]
theorem v0_176_pair : verseCount .Greek v0_176 = 88 ∧ verseTotal .Greek v0_176 = 9615 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:1 (Pym 89, 11066). -/
def v0_177 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Omicron, .Rho, .Alpha, .Kappa, .Alpha],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_177_pair : verseCount .Greek v0_177 = 89 ∧ verseTotal .Greek v0_177 = 11066 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:2 (Pym 80, 8220). -/
def v0_178 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_178_pair : verseCount .Greek v0_178 = 80 ∧ verseTotal .Greek v0_178 = 8220 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:3 (Pym 40, 3192). -/
def v0_179 : VerseOf .Greek := [
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v0_179_pair : verseCount .Greek v0_179 = 40 ∧ verseTotal .Greek v0_179 = 3192 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:4 (Pym 32, 2849). -/
def v0_180 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_180_pair : verseCount .Greek v0_180 = 32 ∧ verseTotal .Greek v0_180 = 2849 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:5 (Pym 93, 8924). -/
def v0_181 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Eta, .Phi, .Alpha, .SigmaFinal]
  ]
theorem v0_181_pair : verseCount .Greek v0_181 = 93 ∧ verseTotal .Greek v0_181 = 8924 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:6 (Pym 49, 4079). -/
def v0_182 : VerseOf .Greek := [
    [.Eta],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_182_pair : verseCount .Greek v0_182 = 49 ∧ verseTotal .Greek v0_182 = 4079 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:7 (Pym 130, 14850). -/
def v0_183 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Omega, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Lambda, .Alpha, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota]
  ]
theorem v0_183_pair : verseCount .Greek v0_183 = 130 ∧ verseTotal .Greek v0_183 = 14850 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:8 (Pym 45, 5457). -/
def v0_184 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_184_pair : verseCount .Greek v0_184 = 45 ∧ verseTotal .Greek v0_184 = 5457 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:9 (Pym 67, 12818). -/
def v0_185 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Eta, .Mu, .Omega, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Omicron, .Omega, .Nu, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Omega, .Nu],
    [.Beta, .Omicron, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_185_pair : verseCount .Greek v0_185 = 67 ∧ verseTotal .Greek v0_185 = 12818 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:10 (Pym 96, 9167). -/
def v0_186 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Delta, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Rho, .Omicron, .Tau, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Lambda, .Omicron, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_186_pair : verseCount .Greek v0_186 = 96 ∧ verseTotal .Greek v0_186 = 9167 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:11 (Pym 66, 5241). -/
def v0_187 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota, .Kappa, .Alpha],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_187_pair : verseCount .Greek v0_187 = 66 ∧ verseTotal .Greek v0_187 = 5241 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:12 (Pym 134, 16696). -/
def v0_188 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Rho, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Gamma, .Kappa, .Omicron, .Pi, .Eta, .Nu],
    [.Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_188_pair : verseCount .Greek v0_188 = 134 ∧ verseTotal .Greek v0_188 = 16696 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:13 (Pym 106, 13662). -/
def v0_189 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Sigma, .Upsilon, .Mu, .Mu, .Epsilon, .Rho, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_189_pair : verseCount .Greek v0_189 = 106 ∧ verseTotal .Greek v0_189 = 13662 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:14 (Pym 71, 7543). -/
def v0_190 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Nu]
  ]
theorem v0_190_pair : verseCount .Greek v0_190 = 71 ∧ verseTotal .Greek v0_190 = 7543 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:15 (Pym 116, 13858). -/
def v0_191 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Chi, .Rho, .Eta, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omega, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_191_pair : verseCount .Greek v0_191 = 116 ∧ verseTotal .Greek v0_191 = 13858 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:16 (Pym 91, 7350). -/
def v0_192 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omega, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Mu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_192_pair : verseCount .Greek v0_192 = 91 ∧ verseTotal .Greek v0_192 = 7350 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:17 (Pym 58, 7716). -/
def v0_193 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omega],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Kappa, .Omega, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v0_193_pair : verseCount .Greek v0_193 = 58 ∧ verseTotal .Greek v0_193 = 7716 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:18 (Pym 108, 11945). -/
def v0_194 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Alpha, .Pi, .Alpha, .Nu, .Omicron, .Nu],
    [.Theta, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Chi, .Rho, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega]
  ]
theorem v0_194_pair : verseCount .Greek v0_194 = 108 ∧ verseTotal .Greek v0_194 = 11945 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:19 (Pym 64, 8415). -/
def v0_195 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Sigma, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omega]
  ]
theorem v0_195_pair : verseCount .Greek v0_195 = 64 ∧ verseTotal .Greek v0_195 = 8415 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:20 (Pym 114, 14682). -/
def v0_196 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omega]
  ]
theorem v0_196_pair : verseCount .Greek v0_196 = 114 ∧ verseTotal .Greek v0_196 = 14682 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:21 (Pym 71, 9333). -/
def v0_197 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Omega, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Epsilon, .Rho, .Delta, .Alpha, .Nu, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_197_pair : verseCount .Greek v0_197 = 71 ∧ verseTotal .Greek v0_197 = 9333 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:22 (Pym 88, 10000). -/
def v0_198 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Omega]
  ]
theorem v0_198_pair : verseCount .Greek v0_198 = 88 ∧ verseTotal .Greek v0_198 = 10000 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:23 (Pym 52, 6377). -/
def v0_199 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_199_pair : verseCount .Greek v0_199 = 52 ∧ verseTotal .Greek v0_199 = 6377 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:24 (Pym 97, 11593). -/
def v0_200 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omega],
    [.Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Tau, .Rho, .Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Rho, .Alpha, .Beta, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_200_pair : verseCount .Greek v0_200 = 97 ∧ verseTotal .Greek v0_200 = 11593 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:25 (Pym 88, 8696). -/
def v0_201 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v0_201_pair : verseCount .Greek v0_201 = 88 ∧ verseTotal .Greek v0_201 = 8696 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:26 (Pym 56, 14127). -/
def v0_202 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Omicron, .Iota, .Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Chi, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Delta, .Eta, .Lambda, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Upsilon, .Kappa, .Tau, .Epsilon, .Upsilon, .Omega],
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon, .Rho, .Omega, .Nu]
  ]
theorem v0_202_pair : verseCount .Greek v0_202 = 56 ∧ verseTotal .Greek v0_202 = 14127 := ⟨rfl, rfl⟩

/-- 1 Corinthians 9:27 (Pym 71, 10856). -/
def v0_203 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omega, .Pi, .Iota, .Alpha, .Zeta, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Alpha, .Gamma, .Omega, .Gamma, .Omega],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omega, .Mu, .Alpha, .Iota]
  ]
theorem v0_203_pair : verseCount .Greek v0_203 = 71 ∧ verseTotal .Greek v0_203 = 10856 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:1 (Pym 96, 9388). -/
def v0_204 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v0_204_pair : verseCount .Greek v0_204 = 96 ∧ verseTotal .Greek v0_204 = 9388 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:2 (Pym 56, 5623). -/
def v0_205 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .Nu],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta]
  ]
theorem v0_205_pair : verseCount .Greek v0_205 = 56 ∧ verseTotal .Greek v0_205 = 5623 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:3 (Pym 37, 4406). -/
def v0_206 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Beta, .Rho, .Omega, .Mu, .Alpha],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu]
  ]
theorem v0_206_pair : verseCount .Greek v0_206 = 37 ∧ verseTotal .Greek v0_206 = 4406 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:4 (Pym 93, 9023). -/
def v0_207 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Nu, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_207_pair : verseCount .Greek v0_207 = 93 ∧ verseTotal .Greek v0_207 = 9023 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:5 (Pym 64, 7725). -/
def v0_208 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Rho, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Rho, .Eta, .Mu, .Omega]
  ]
theorem v0_208_pair : verseCount .Greek v0_208 = 64 ∧ verseTotal .Greek v0_208 = 7725 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:6 (Pym 80, 8024). -/
def v0_209 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Pi, .Omicron, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_209_pair : verseCount .Greek v0_209 = 80 ∧ verseTotal .Greek v0_209 = 8024 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:7 (Pym 97, 8959). -/
def v0_210 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v0_210_pair : verseCount .Greek v0_210 = 97 ∧ verseTotal .Greek v0_210 = 8959 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:8 (Pym 75, 8131). -/
def v0_211 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Rho, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Delta, .Epsilon, .SigmaFinal]
  ]
theorem v0_211_pair : verseCount .Greek v0_211 = 75 ∧ verseTotal .Greek v0_211 = 8131 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:9 (Pym 73, 11445). -/
def v0_212 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Phi, .Epsilon, .Omega, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Lambda, .Upsilon, .Nu, .Tau, .Omicron]
  ]
theorem v0_212_pair : verseCount .Greek v0_212 = 73 ∧ verseTotal .Greek v0_212 = 11445 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:10 (Pym 66, 8126). -/
def v0_213 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omega, .Lambda, .Omicron, .Nu, .Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Lambda, .Omicron, .Theta, .Rho, .Epsilon, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_213_pair : verseCount .Greek v0_213 = 66 ∧ verseTotal .Greek v0_213 = 8126 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:11 (Pym 88, 11885). -/
def v0_214 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Pi, .Iota, .Kappa, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_214_pair : verseCount .Greek v0_214 = 88 ∧ verseTotal .Greek v0_214 = 11885 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:12 (Pym 30, 4449). -/
def v0_215 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron],
    [.Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Nu, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Sigma, .Eta]
  ]
theorem v0_215_pair : verseCount .Greek v0_215 = 30 ∧ verseTotal .Greek v0_215 = 4449 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:13 (Pym 145, 14702). -/
def v0_216 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Lambda, .Eta, .Phi, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v0_216_pair : verseCount .Greek v0_216 = 145 ∧ verseTotal .Greek v0_216 = 14702 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:14 (Pym 43, 4690). -/
def v0_217 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Pi, .Epsilon, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_217_pair : verseCount .Greek v0_217 = 43 ∧ verseTotal .Greek v0_217 = 4690 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:15 (Pym 32, 4657). -/
def v0_218 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Phi, .Rho, .Omicron, .Nu, .Iota, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Phi, .Eta, .Mu, .Iota]
  ]
theorem v0_218_pair : verseCount .Greek v0_218 = 32 ∧ verseTotal .Greek v0_218 = 4657 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:16 (Pym 122, 19419). -/
def v0_219 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Kappa, .Lambda, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_219_pair : verseCount .Greek v0_219 = 122 ∧ verseTotal .Greek v0_219 = 19419 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:17 (Pym 64, 6958). -/
def v0_220 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_220_pair : verseCount .Greek v0_220 = 64 ∧ verseTotal .Greek v0_220 = 6958 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:18 (Pym 76, 8993). -/
def v0_221 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_221_pair : verseCount .Greek v0_221 = 76 ∧ verseTotal .Greek v0_221 = 8993 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:19 (Pym 48, 6623). -/
def v0_222 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Eta, .Mu, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Theta, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_222_pair : verseCount .Greek v0_222 = 48 ∧ verseTotal .Greek v0_222 = 6623 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:20 (Pym 80, 10607). -/
def v0_223 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Alpha],
    [.Theta, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega],
    [.Theta, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_223_pair : verseCount .Greek v0_223 = 80 ∧ verseTotal .Greek v0_223 = 10607 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:21 (Pym 100, 10408). -/
def v0_224 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_224_pair : verseCount .Greek v0_224 = 100 ∧ verseTotal .Greek v0_224 = 10408 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:22 (Pym 45, 5254). -/
def v0_225 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_225_pair : verseCount .Greek v0_225 = 45 ∧ verseTotal .Greek v0_225 = 5254 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:23 (Pym 61, 5609). -/
def v0_226 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota]
  ]
theorem v0_226_pair : verseCount .Greek v0_226 = 61 ∧ verseTotal .Greek v0_226 = 5609 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:24 (Pym 36, 5325). -/
def v0_227 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_227_pair : verseCount .Greek v0_227 = 36 ∧ verseTotal .Greek v0_227 = 5325 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:25 (Pym 64, 5885). -/
def v0_228 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_228_pair : verseCount .Greek v0_228 = 64 ∧ verseTotal .Greek v0_228 = 5885 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:26 (Pym 32, 4262). -/
def v0_229 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_229_pair : verseCount .Greek v0_229 = 32 ∧ verseTotal .Greek v0_229 = 4262 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:27 (Pym 105, 9618). -/
def v0_230 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_230_pair : verseCount .Greek v0_230 = 105 ∧ verseTotal .Greek v0_230 = 9618 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:28 (Pym 81, 7499). -/
def v0_231 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Theta, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Eta, .Nu, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_231_pair : verseCount .Greek v0_231 = 81 ∧ verseTotal .Greek v0_231 = 7499 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:29 (Pym 93, 11223). -/
def v0_232 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha, .Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_232_pair : verseCount .Greek v0_232 = 93 ∧ verseTotal .Greek v0_232 = 11223 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:30 (Pym 49, 9485). -/
def v0_233 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Chi, .Omega],
    [.Tau, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_233_pair : verseCount .Greek v0_233 = 49 ∧ verseTotal .Greek v0_233 = 9485 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:31 (Pym 61, 5050). -/
def v0_234 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_234_pair : verseCount .Greek v0_234 = 61 ∧ verseTotal .Greek v0_234 = 5050 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:32 (Pym 59, 4040). -/
def v0_235 : VerseOf .Greek := [
    [.Alpha, .Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_235_pair : verseCount .Greek v0_235 = 59 ∧ verseTotal .Greek v0_235 = 4040 := ⟨rfl, rfl⟩

/-- 1 Corinthians 10:33 (Pym 74, 12754). -/
def v0_236 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Omega],
    [.Mu, .Eta],
    [.Zeta, .Eta, .Tau, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omicron, .Rho, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_236_pair : verseCount .Greek v0_236 = 74 ∧ verseTotal .Greek v0_236 = 12754 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:1 (Pym 33, 4735). -/
def v0_237 : VerseOf .Greek := [
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_237_pair : verseCount .Greek v0_237 = 33 ∧ verseTotal .Greek v0_237 = 4735 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:2 (Pym 72, 8255). -/
def v0_238 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_238_pair : verseCount .Greek v0_238 = 72 ∧ verseTotal .Greek v0_238 = 8255 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:3 (Pym 96, 10705). -/
def v0_239 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_239_pair : verseCount .Greek v0_239 = 96 ∧ verseTotal .Greek v0_239 = 10705 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:4 (Pym 72, 10932). -/
def v0_240 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_240_pair : verseCount .Greek v0_240 = 72 ∧ verseTotal .Greek v0_240 = 10932 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:5 (Pym 111, 13706). -/
def v0_241 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Omega],
    [.Tau, .Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Upsilon, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_241_pair : verseCount .Greek v0_241 = 111 ∧ verseTotal .Greek v0_241 = 13706 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:6 (Pym 88, 8926). -/
def v0_242 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta],
    [.Xi, .Upsilon, .Rho, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v0_242_pair : verseCount .Greek v0_242 = 88 ∧ verseTotal .Greek v0_242 = 8926 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:7 (Pym 90, 8997). -/
def v0_243 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Rho],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_243_pair : verseCount .Greek v0_243 = 90 ∧ verseTotal .Greek v0_243 = 8997 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:8 (Pym 40, 3090). -/
def v0_244 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Kappa],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_244_pair : verseCount .Greek v0_244 = 40 ∧ verseTotal .Greek v0_244 = 3090 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:9 (Pym 52, 3308). -/
def v0_245 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v0_245_pair : verseCount .Greek v0_245 = 52 ∧ verseTotal .Greek v0_245 = 3308 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:10 (Pym 61, 6784). -/
def v0_246 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_246_pair : verseCount .Greek v0_246 = 61 ∧ verseTotal .Greek v0_246 = 6784 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:11 (Pym 51, 8322). -/
def v0_247 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_247_pair : verseCount .Greek v0_247 = 51 ∧ verseTotal .Greek v0_247 = 8322 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:12 (Pym 69, 8306). -/
def v0_248 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_248_pair : verseCount .Greek v0_248 = 69 ∧ verseTotal .Greek v0_248 = 8306 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:13 (Pym 67, 8325). -/
def v0_249 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Epsilon, .Pi, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Upsilon, .Pi, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_249_pair : verseCount .Greek v0_249 = 67 ∧ verseTotal .Greek v0_249 = 8325 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:14 (Pym 58, 6650). -/
def v0_250 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Eta],
    [.Phi, .Upsilon, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Omicron, .Mu, .Alpha],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_250_pair : verseCount .Greek v0_250 = 58 ∧ verseTotal .Greek v0_250 = 6650 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:15 (Pym 56, 4125). -/
def v0_251 : VerseOf .Greek := [
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Kappa, .Omicron, .Mu, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Kappa, .Omicron, .Mu, .Eta],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota]
  ]
theorem v0_251_pair : verseCount .Greek v0_251 = 56 ∧ verseTotal .Greek v0_251 = 4125 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:16 (Pym 80, 7127). -/
def v0_252 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Nu, .Epsilon, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Iota],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_252_pair : verseCount .Greek v0_252 = 80 ∧ verseTotal .Greek v0_252 = 7127 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:17 (Pym 70, 8547). -/
def v0_253 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Rho, .Epsilon, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Eta, .Sigma, .Sigma, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_253_pair : verseCount .Greek v0_253 = 70 ∧ verseTotal .Greek v0_253 = 8547 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:18 (Pym 82, 12603). -/
def v0_254 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega]
  ]
theorem v0_254_pair : verseCount .Greek v0_254 = 82 ∧ verseTotal .Greek v0_254 = 12603 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:19 (Pym 64, 4222). -/
def v0_255 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_255_pair : verseCount .Greek v0_255 = 64 ∧ verseTotal .Greek v0_255 = 4222 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:20 (Pym 57, 7980). -/
def v0_256 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_256_pair : verseCount .Greek v0_256 = 57 ∧ verseTotal .Greek v0_256 = 7980 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:21 (Pym 68, 5086). -/
def v0_257 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Epsilon, .Iota]
  ]
theorem v0_257_pair : verseCount .Greek v0_257 = 68 ∧ verseTotal .Greek v0_257 = 5086 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:22 (Pym 138, 17629). -/
def v0_258 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Iota, .Sigma, .Chi, .Upsilon, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omega]
  ]
theorem v0_258_pair : verseCount .Greek v0_258 = 138 ∧ verseTotal .Greek v0_258 = 17629 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:23 (Pym 90, 9266). -/
def v0_259 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Iota, .Delta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v0_259_pair : verseCount .Greek v0_259 = 90 ∧ verseTotal .Greek v0_259 = 9266 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:24 (Pym 90, 11125). -/
def v0_260 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_260_pair : verseCount .Greek v0_260 = 90 ∧ verseTotal .Greek v0_260 = 11125 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:25 (Pym 132, 14760). -/
def v0_261 : VerseOf .Greek := [
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Mu, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Sigma, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Iota, .Nu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Mu, .Nu, .Eta, .Sigma, .Iota, .Nu]
  ]
theorem v0_261_pair : verseCount .Greek v0_261 = 132 ∧ verseTotal .Greek v0_261 = 14760 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:26 (Pym 93, 9478). -/
def v0_262 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Iota, .Nu, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Eta]
  ]
theorem v0_262_pair : verseCount .Greek v0_262 = 93 ∧ verseTotal .Greek v0_262 = 9478 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:27 (Pym 95, 13990). -/
def v0_263 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Pi, .Iota, .Nu, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_263_pair : verseCount .Greek v0_263 = 95 ∧ verseTotal .Greek v0_263 = 13990 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:28 (Pym 73, 11307). -/
def v0_264 : VerseOf .Greek := [
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Iota, .Nu, .Epsilon, .Tau, .Omega]
  ]
theorem v0_264_pair : verseCount .Greek v0_264 = 73 ∧ verseTotal .Greek v0_264 = 11307 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:29 (Pym 59, 6875). -/
def v0_265 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Nu, .Epsilon, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v0_265_pair : verseCount .Greek v0_265 = 59 ∧ verseTotal .Greek v0_265 = 6875 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:30 (Pym 57, 5585). -/
def v0_266 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Rho, .Omega, .Sigma, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Iota, .Mu, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Iota]
  ]
theorem v0_266_pair : verseCount .Greek v0_266 = 57 ∧ verseTotal .Greek v0_266 = 5585 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:31 (Pym 37, 2615). -/
def v0_267 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_267_pair : verseCount .Greek v0_267 = 37 ∧ verseTotal .Greek v0_267 = 2615 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:32 (Pym 59, 6954). -/
def v0_268 : VerseOf .Greek := [
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Theta, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_268_pair : verseCount .Greek v0_268 = 59 ∧ verseTotal .Greek v0_268 = 6954 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:33 (Pym 54, 6811). -/
def v0_269 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_269_pair : verseCount .Greek v0_269 = 54 ∧ verseTotal .Greek v0_269 = 6811 := ⟨rfl, rfl⟩

/-- 1 Corinthians 11:34 (Pym 73, 7920). -/
def v0_270 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Alpha],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Xi, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v0_270_pair : verseCount .Greek v0_270 = 73 ∧ verseTotal .Greek v0_270 = 7920 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:1 (Pym 44, 5874). -/
def v0_271 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu]
  ]
theorem v0_271_pair : verseCount .Greek v0_271 = 44 ∧ verseTotal .Greek v0_271 = 5874 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:2 (Pym 58, 6395). -/
def v0_272 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Eta, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Phi, .Omega, .Nu, .Alpha],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Eta, .Gamma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Pi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_272_pair : verseCount .Greek v0_272 = 58 ∧ verseTotal .Greek v0_272 = 6395 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:3 (Pym 112, 11959). -/
def v0_273 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_273_pair : verseCount .Greek v0_273 = 112 ∧ verseTotal .Greek v0_273 = 11959 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:4 (Pym 41, 4657). -/
def v0_274 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_274_pair : verseCount .Greek v0_274 = 41 ∧ verseTotal .Greek v0_274 = 4657 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:5 (Pym 42, 3738). -/
def v0_275 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_275_pair : verseCount .Greek v0_275 = 42 ∧ verseTotal .Greek v0_275 = 3738 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:6 (Pym 63, 5759). -/
def v0_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_276_pair : verseCount .Greek v0_276 = 63 ∧ verseTotal .Greek v0_276 = 5759 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:7 (Pym 51, 7709). -/
def v0_277 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v0_277_pair : verseCount .Greek v0_277 = 51 ∧ verseTotal .Greek v0_277 = 7709 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:8 (Pym 74, 10023). -/
def v0_278 : VerseOf .Greek := [
    [.Omega],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v0_278_pair : verseCount .Greek v0_278 = 74 ∧ verseTotal .Greek v0_278 = 10023 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:9 (Pym 62, 10974). -/
def v0_279 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Iota, .Alpha, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Nu, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_279_pair : verseCount .Greek v0_279 = 62 ∧ verseTotal .Greek v0_279 = 10974 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:10 (Pym 93, 14328). -/
def v0_280 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Gamma, .Epsilon, .Nu, .Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Iota, .Alpha],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omega, .Nu]
  ]
theorem v0_280_pair : verseCount .Greek v0_280 = 93 ∧ verseTotal .Greek v0_280 = 14328 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:11 (Pym 69, 7638). -/
def v0_281 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Delta, .Iota, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_281_pair : verseCount .Greek v0_281 = 69 ∧ verseTotal .Greek v0_281 = 7638 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:12 (Pym 98, 12146). -/
def v0_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_282_pair : verseCount .Greek v0_282 = 98 ∧ verseTotal .Greek v0_282 = 12146 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:13 (Pym 125, 9537). -/
def v0_283 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Epsilon, .Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Tau, .Iota, .Sigma, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v0_283_pair : verseCount .Greek v0_283 = 125 ∧ verseTotal .Greek v0_283 = 9537 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:14 (Pym 36, 3274). -/
def v0_284 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v0_284_pair : verseCount .Greek v0_284 = 36 ∧ verseTotal .Greek v0_284 = 3274 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:15 (Pym 76, 10843). -/
def v0_285 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron],
    [.Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_285_pair : verseCount .Greek v0_285 = 76 ∧ verseTotal .Greek v0_285 = 10843 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:16 (Pym 83, 11299). -/
def v0_286 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_286_pair : verseCount .Greek v0_286 = 83 ∧ verseTotal .Greek v0_286 = 11299 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:17 (Pym 50, 5403). -/
def v0_287 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Epsilon, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Omicron, .Sigma, .Phi, .Rho, .Eta, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_287_pair : verseCount .Greek v0_287 = 50 ∧ verseTotal .Greek v0_287 = 5403 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:18 (Pym 59, 7749). -/
def v0_288 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_288_pair : verseCount .Greek v0_288 = 59 ∧ verseTotal .Greek v0_288 = 7749 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:19 (Pym 29, 3176). -/
def v0_289 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v0_289_pair : verseCount .Greek v0_289 = 29 ∧ verseTotal .Greek v0_289 = 3176 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:20 (Pym 25, 2003). -/
def v0_290 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v0_290_pair : verseCount .Greek v0_290 = 25 ∧ verseTotal .Greek v0_290 = 2003 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:21 (Pym 86, 12451). -/
def v0_291 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Iota, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega]
  ]
theorem v0_291_pair : verseCount .Greek v0_291 = 86 ∧ verseTotal .Greek v0_291 = 12451 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:22 (Pym 71, 7747). -/
def v0_292 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_292_pair : verseCount .Greek v0_292 = 71 ∧ verseTotal .Greek v0_292 = 7747 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:23 (Pym 116, 13440). -/
def v0_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Tau, .Iota, .Mu, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v0_293_pair : verseCount .Greek v0_293 = 116 ∧ verseTotal .Greek v0_293 = 13440 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:24 (Pym 88, 12439). -/
def v0_294 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Eta, .Nu]
  ]
theorem v0_294_pair : verseCount .Greek v0_294 = 88 ∧ verseTotal .Greek v0_294 = 12439 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:25 (Pym 58, 8050). -/
def v0_295 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Eta],
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Omega, .Sigma, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta]
  ]
theorem v0_295_pair : verseCount .Greek v0_295 = 58 ∧ verseTotal .Greek v0_295 = 8050 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:26 (Pym 78, 7267). -/
def v0_296 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Lambda, .Eta]
  ]
theorem v0_296_pair : verseCount .Greek v0_296 = 78 ∧ verseTotal .Greek v0_296 = 7267 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:27 (Pym 37, 4849). -/
def v0_297 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_297_pair : verseCount .Greek v0_297 = 37 ∧ verseTotal .Greek v0_297 = 4849 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:28 (Pym 149, 17450). -/
def v0_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Iota, .Alpha, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Eta, .Mu, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Beta, .Epsilon, .Rho, .Nu, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omega, .Nu]
  ]
theorem v0_298_pair : verseCount .Greek v0_298 = 149 ∧ verseTotal .Greek v0_298 = 17450 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:29 (Pym 67, 5696). -/
def v0_299 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v0_299_pair : verseCount .Greek v0_299 = 67 ∧ verseTotal .Greek v0_299 = 5696 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:30 (Pym 77, 9429). -/
def v0_300 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Iota, .Alpha, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_300_pair : verseCount .Greek v0_300 = 77 ∧ verseTotal .Greek v0_300 = 9429 := ⟨rfl, rfl⟩

/-- 1 Corinthians 12:31 (Pym 63, 5221). -/
def v0_301 : VerseOf .Greek := [
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Mu, .Iota]
  ]
theorem v0_301_pair : verseCount .Greek v0_301 = 63 ∧ verseTotal .Greek v0_301 = 5221 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:1 (Pym 89, 12912). -/
def v0_302 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha],
    [.Chi, .Alpha, .Lambda, .Kappa, .Omicron, .SigmaFinal],
    [.Eta, .Chi, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Upsilon, .Mu, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Lambda, .Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu]
  ]
theorem v0_302_pair : verseCount .Greek v0_302 = 89 ∧ verseTotal .Greek v0_302 = 12912 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:2 (Pym 120, 14237). -/
def v0_303 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Omega],
    [.Tau, .Alpha],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Rho, .Eta],
    [.Mu, .Epsilon, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Nu, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v0_303_pair : verseCount .Greek v0_303 = 120 ∧ verseTotal .Greek v0_303 = 14237 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:3 (Pym 92, 13286). -/
def v0_304 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Psi, .Omega, .Mu, .Iota, .Sigma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Omega, .Phi, .Epsilon, .Lambda, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v0_304_pair : verseCount .Greek v0_304 = 92 ∧ verseTotal .Greek v0_304 = 13286 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:4 (Pym 71, 7444). -/
def v0_305 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Omicron, .Upsilon],
    [.Zeta, .Eta, .Lambda, .Omicron, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Pi, .Epsilon, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Phi, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_305_pair : verseCount .Greek v0_305 = 71 ∧ verseTotal .Greek v0_305 = 7444 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:5 (Pym 58, 6473). -/
def v0_306 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Xi, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu]
  ]
theorem v0_306_pair : verseCount .Greek v0_306 = 58 ∧ verseTotal .Greek v0_306 = 6473 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:6 (Pym 39, 3355). -/
def v0_307 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Gamma, .Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_307_pair : verseCount .Greek v0_307 = 39 ∧ verseTotal .Greek v0_307 = 3355 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:7 (Pym 49, 4068). -/
def v0_308 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v0_308_pair : verseCount .Greek v0_308 = 49 ∧ verseTotal .Greek v0_308 = 4068 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:8 (Pym 95, 9239). -/
def v0_309 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Nu, .Omega, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_309_pair : verseCount .Greek v0_309 = 95 ∧ verseTotal .Greek v0_309 = 9239 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:9 (Pym 44, 4691). -/
def v0_310 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_310_pair : verseCount .Greek v0_310 = 44 ∧ verseTotal .Greek v0_310 = 4691 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:10 (Pym 43, 3498). -/
def v0_311 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_311_pair : verseCount .Greek v0_311 = 43 ∧ verseTotal .Greek v0_311 = 3498 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:11 (Pym 95, 10093). -/
def v0_312 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Mu, .Eta, .Nu],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Gamma, .Eta, .Kappa, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_312_pair : verseCount .Greek v0_312 = 95 ∧ verseTotal .Greek v0_312 = 10093 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:12 (Pym 116, 13908). -/
def v0_313 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Delta, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Pi, .Tau, .Rho, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .Nu, .Iota, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Nu]
  ]
theorem v0_313_pair : verseCount .Greek v0_313 = 116 ∧ verseTotal .Greek v0_313 = 13908 := ⟨rfl, rfl⟩

/-- 1 Corinthians 13:13 (Pym 58, 6503). -/
def v0_314 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_314_pair : verseCount .Greek v0_314 = 58 ∧ verseTotal .Greek v0_314 = 6503 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:1 (Pym 59, 5749). -/
def v0_315 : VerseOf .Greek := [
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon]
  ]
theorem v0_315_pair : verseCount .Greek v0_315 = 59 ∧ verseTotal .Greek v0_315 = 5749 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:2 (Pym 77, 8417). -/
def v0_316 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha]
  ]
theorem v0_316_pair : verseCount .Greek v0_316 = 77 ∧ verseTotal .Greek v0_316 = 8417 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:3 (Pym 62, 5384). -/
def v0_317 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Iota, .Alpha, .Nu]
  ]
theorem v0_317_pair : verseCount .Greek v0_317 = 62 ∧ verseTotal .Greek v0_317 = 5384 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:4 (Pym 58, 6382). -/
def v0_318 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota]
  ]
theorem v0_318_pair : verseCount .Greek v0_318 = 58 ∧ verseTotal .Greek v0_318 = 6382 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:5 (Pym 130, 13534). -/
def v0_319 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Eta],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Eta]
  ]
theorem v0_319_pair : verseCount .Greek v0_319 = 130 ∧ verseTotal .Greek v0_319 = 13534 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:6 (Pym 111, 14780). -/
def v0_320 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Sigma, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omega],
    [.Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Eta],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta]
  ]
theorem v0_320_pair : verseCount .Greek v0_320 = 111 ∧ verseTotal .Greek v0_320 = 14780 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:7 (Pym 112, 14440). -/
def v0_321 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Psi, .Upsilon, .Chi, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Gamma, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Omega],
    [.Pi, .Omega, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron],
    [.Kappa, .Iota, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v0_321_pair : verseCount .Greek v0_321 = 112 ∧ verseTotal .Greek v0_321 = 14440 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:8 (Pym 56, 5344). -/
def v0_322 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Xi],
    [.Delta, .Omega],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Alpha, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Nu]
  ]
theorem v0_322_pair : verseCount .Greek v0_322 = 56 ∧ verseTotal .Greek v0_322 = 5344 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:9 (Pym 98, 12347). -/
def v0_323 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Upsilon, .Sigma, .Eta, .Mu, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Delta, .Omega, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Epsilon, .Rho, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_323_pair : verseCount .Greek v0_323 = 98 ∧ verseTotal .Greek v0_323 = 12347 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:10 (Pym 49, 8424). -/
def v0_324 : VerseOf .Greek := [
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota],
    [.Tau, .Upsilon, .Chi, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta],
    [.Phi, .Omega, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Phi, .Omega, .Nu, .Omicron, .Nu]
  ]
theorem v0_324_pair : verseCount .Greek v0_324 = 49 ∧ verseTotal .Greek v0_324 = 8424 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:11 (Pym 77, 8883). -/
def v0_325 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omega],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_325_pair : verseCount .Greek v0_325 = 77 ∧ verseTotal .Greek v0_325 = 8883 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:12 (Pym 86, 10109). -/
def v0_326 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon]
  ]
theorem v0_326_pair : verseCount .Greek v0_326 = 86 ∧ verseTotal .Greek v0_326 = 10109 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:13 (Pym 39, 5466). -/
def v0_327 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Eta]
  ]
theorem v0_327_pair : verseCount .Greek v0_327 = 39 ∧ verseTotal .Greek v0_327 = 5466 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:14 (Pym 67, 9280). -/
def v0_328 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Mu, .Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_328_pair : verseCount .Greek v0_328 = 67 ∧ verseTotal .Greek v0_328 = 9280 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:15 (Pym 80, 13041). -/
def v0_329 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Iota],
    [.Psi, .Alpha, .Lambda, .Omega],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Psi, .Alpha, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Iota]
  ]
theorem v0_329_pair : verseCount .Greek v0_329 = 80 ∧ verseTotal .Greek v0_329 = 13041 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:16 (Pym 102, 11513). -/
def v0_330 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Iota, .Omega, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Sigma, .Eta],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu]
  ]
theorem v0_330_pair : verseCount .Greek v0_330 = 102 ∧ verseTotal .Greek v0_330 = 11513 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:17 (Pym 49, 5592). -/
def v0_331 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_331_pair : verseCount .Greek v0_331 = 49 ∧ verseTotal .Greek v0_331 = 5592 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:18 (Pym 42, 9427). -/
def v0_332 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega]
  ]
theorem v0_332_pair : verseCount .Greek v0_332 = 42 ∧ verseTotal .Greek v0_332 = 9427 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:19 (Pym 86, 10545). -/
def v0_333 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Eta, .Sigma, .Omega],
    [.Eta],
    [.Mu, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta]
  ]
theorem v0_333_pair : verseCount .Greek v0_333 = 86 ∧ verseTotal .Greek v0_333 = 10545 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:20 (Pym 78, 5417). -/
def v0_334 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Phi, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha],
    [.Nu, .Eta, .Pi, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Phi, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_334_pair : verseCount .Greek v0_334 = 78 ∧ verseTotal .Greek v0_334 = 5417 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:21 (Pym 108, 17147). -/
def v0_335 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Epsilon, .Iota, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omega],
    [.Tau, .Omega],
    [.Lambda, .Alpha, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v0_335_pair : verseCount .Greek v0_335 = 108 ∧ verseTotal .Greek v0_335 = 17147 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:22 (Pym 106, 13100). -/
def v0_336 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_336_pair : verseCount .Greek v0_336 = 106 ∧ verseTotal .Greek v0_336 = 13100 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:23 (Pym 106, 11323). -/
def v0_337 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Omicron, .Lambda, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_337_pair : verseCount .Greek v0_337 = 106 ∧ verseTotal .Greek v0_337 = 11323 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:24 (Pym 88, 11380). -/
def v0_338 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Iota, .Delta, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v0_338_pair : verseCount .Greek v0_338 = 88 ∧ verseTotal .Greek v0_338 = 11380 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:25 (Pym 110, 16068). -/
def v0_339 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Alpha],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_339_pair : verseCount .Greek v0_339 = 110 ∧ verseTotal .Greek v0_339 = 16068 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:26 (Pym 122, 14693). -/
def v0_340 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Psi, .Alpha, .Lambda, .Mu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v0_340_pair : verseCount .Greek v0_340 = 122 ∧ verseTotal .Greek v0_340 = 14693 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:27 (Pym 70, 7152). -/
def v0_341 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Eta],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Epsilon, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v0_341_pair : verseCount .Greek v0_341 = 70 ∧ verseTotal .Greek v0_341 = 7152 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:28 (Pym 58, 7550). -/
def v0_342 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Eta],
    [.Delta, .Iota, .Epsilon, .Rho, .Mu, .Eta, .Nu, .Epsilon, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Sigma, .Iota, .Gamma, .Alpha, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v0_342_pair : verseCount .Greek v0_342 = 58 ∧ verseTotal .Greek v0_342 = 7550 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:29 (Pym 52, 5405). -/
def v0_343 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Eta],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu]
  ]
theorem v0_343_pair : verseCount .Greek v0_343 = 52 ∧ verseTotal .Greek v0_343 = 5405 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:30 (Pym 40, 5912). -/
def v0_344 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Omega],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Gamma, .Alpha, .Tau, .Omega]
  ]
theorem v0_344_pair : verseCount .Greek v0_344 = 40 ∧ verseTotal .Greek v0_344 = 5912 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:31 (Pym 73, 6992). -/
def v0_345 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_345_pair : verseCount .Greek v0_345 = 73 ∧ verseTotal .Greek v0_345 = 6992 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:32 (Pym 39, 5652). -/
def v0_346 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_346_pair : verseCount .Greek v0_346 = 39 ∧ verseTotal .Greek v0_346 = 5652 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:33 (Pym 70, 7747). -/
def v0_347 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_347_pair : verseCount .Greek v0_347 = 70 ∧ verseTotal .Greek v0_347 = 7747 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:34 (Pym 100, 10035). -/
def v0_348 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Iota, .Gamma, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v0_348_pair : verseCount .Greek v0_348 = 100 ∧ verseTotal .Greek v0_348 = 10035 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:35 (Pym 92, 9509). -/
def v0_349 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Mu, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v0_349_pair : verseCount .Greek v0_349 = 92 ∧ verseTotal .Greek v0_349 = 9509 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:36 (Pym 51, 6299). -/
def v0_350 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v0_350_pair : verseCount .Greek v0_350 = 51 ∧ verseTotal .Greek v0_350 = 6299 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:37 (Pym 71, 9293). -/
def v0_351 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Omega],
    [.Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_351_pair : verseCount .Greek v0_351 = 71 ∧ verseTotal .Greek v0_351 = 9293 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:38 (Pym 22, 1123). -/
def v0_352 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v0_352_pair : verseCount .Greek v0_352 = 22 ∧ verseTotal .Greek v0_352 = 1123 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:39 (Pym 62, 8732). -/
def v0_353 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_353_pair : verseCount .Greek v0_353 = 62 ∧ verseTotal .Greek v0_353 = 8732 := ⟨rfl, rfl⟩

/-- 1 Corinthians 14:40 (Pym 36, 4665). -/
def v0_354 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .Xi, .Iota, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Omega]
  ]
theorem v0_354_pair : verseCount .Greek v0_354 = 36 ∧ verseTotal .Greek v0_354 = 4665 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:1 (Pym 78, 7534). -/
def v0_355 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Zeta, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_355_pair : verseCount .Greek v0_355 = 78 ∧ verseTotal .Greek v0_355 = 7534 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:2 (Pym 73, 7735). -/
def v0_356 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Iota, .Nu, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Kappa, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_356_pair : verseCount .Greek v0_356 = 73 ∧ verseTotal .Greek v0_356 = 7735 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:3 (Pym 87, 11294). -/
def v0_357 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal]
  ]
theorem v0_357_pair : verseCount .Greek v0_357 = 87 ∧ verseTotal .Greek v0_357 = 11294 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:4 (Pym 53, 5187). -/
def v0_358 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Alpha, .Phi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal]
  ]
theorem v0_358_pair : verseCount .Greek v0_358 = 53 ∧ verseTotal .Greek v0_358 = 5187 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:5 (Pym 28, 3987). -/
def v0_359 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Kappa, .Eta, .Phi, .Alpha],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha]
  ]
theorem v0_359_pair : verseCount .Greek v0_359 = 28 ∧ verseTotal .Greek v0_359 = 3987 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:6 (Pym 88, 9818). -/
def v0_360 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Omega, .Phi, .Theta, .Eta],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Pi, .Alpha, .Xi],
    [.Epsilon, .Xi],
    [.Omega, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v0_360_pair : verseCount .Greek v0_360 = 88 ∧ verseTotal .Greek v0_360 = 9818 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:7 (Pym 39, 5619). -/
def v0_361 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Omega, .Phi, .Theta, .Eta],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omega],
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_361_pair : verseCount .Greek v0_361 = 39 ∧ verseTotal .Greek v0_361 = 5619 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:8 (Pym 42, 7850). -/
def v0_362 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Tau, .Rho, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Omega, .Phi, .Theta, .Eta],
    [.Kappa, .Alpha, .Mu, .Omicron, .Iota]
  ]
theorem v0_362_pair : verseCount .Greek v0_362 = 42 ∧ verseTotal .Greek v0_362 = 7850 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:9 (Pym 95, 10927). -/
def v0_363 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_363_pair : verseCount .Greek v0_363 = 95 ∧ verseTotal .Greek v0_363 = 10927 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:10 (Pym 123, 13545). -/
def v0_364 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Iota, .Alpha, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v0_364_pair : verseCount .Greek v0_364 = 123 ∧ verseTotal .Greek v0_364 = 13545 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:11 (Pym 55, 8308). -/
def v0_365 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_365_pair : verseCount .Greek v0_365 = 55 ∧ verseTotal .Greek v0_365 = 8308 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:12 (Pym 89, 11004). -/
def v0_366 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_366_pair : verseCount .Greek v0_366 = 89 ∧ verseTotal .Greek v0_366 = 11004 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:13 (Pym 47, 5461). -/
def v0_367 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota]
  ]
theorem v0_367_pair : verseCount .Greek v0_367 = 47 ∧ verseTotal .Greek v0_367 = 5461 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:14 (Pym 62, 6778). -/
def v0_368 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Rho, .Alpha],
    [.Tau, .Omicron],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_368_pair : verseCount .Greek v0_368 = 62 ∧ verseTotal .Greek v0_368 = 6778 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:15 (Pym 122, 12388). -/
def v0_369 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Alpha, .Rho, .Alpha],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_369_pair : verseCount .Greek v0_369 = 122 ∧ verseTotal .Greek v0_369 = 12388 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:16 (Pym 44, 3812). -/
def v0_370 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota]
  ]
theorem v0_370_pair : verseCount .Greek v0_370 = 44 ∧ verseTotal .Greek v0_370 = 3812 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:17 (Pym 66, 8224). -/
def v0_371 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Alpha],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_371_pair : verseCount .Greek v0_371 = 66 ∧ verseTotal .Greek v0_371 = 8224 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:18 (Pym 35, 4396). -/
def v0_372 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Pi, .Omega, .Lambda, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v0_372_pair : verseCount .Greek v0_372 = 35 ∧ verseTotal .Greek v0_372 = 4396 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:19 (Pym 72, 9701). -/
def v0_373 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Zeta, .Omega, .Eta],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Eta, .Lambda, .Pi, .Iota, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Epsilon, .Iota, .Nu, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v0_373_pair : verseCount .Greek v0_373 = 72 ∧ verseTotal .Greek v0_373 = 9701 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:20 (Pym 51, 6542). -/
def v0_374 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Eta, .Gamma, .Epsilon, .Rho, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v0_374_pair : verseCount .Greek v0_374 = 51 ∧ verseTotal .Greek v0_374 = 6542 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:21 (Pym 54, 5914). -/
def v0_375 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Delta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v0_375_pair : verseCount .Greek v0_375 = 54 ∧ verseTotal .Greek v0_375 = 5914 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:22 (Pym 74, 11589). -/
def v0_376 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Theta, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_376_pair : verseCount .Greek v0_376 = 74 ∧ verseTotal .Greek v0_376 = 11589 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:23 (Pym 72, 11036). -/
def v0_377 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Delta, .Iota, .Omega],
    [.Tau, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_377_pair : verseCount .Greek v0_377 = 72 ∧ verseTotal .Greek v0_377 = 11036 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:24 (Pym 97, 9713). -/
def v0_378 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omega],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Eta],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu]
  ]
theorem v0_378_pair : verseCount .Greek v0_378 = 97 ∧ verseTotal .Greek v0_378 = 9713 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:25 (Pym 63, 8887). -/
def v0_379 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_379_pair : verseCount .Greek v0_379 = 63 ∧ verseTotal .Greek v0_379 = 8887 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:26 (Pym 32, 3812). -/
def v0_380 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_380_pair : verseCount .Greek v0_380 = 32 ∧ verseTotal .Greek v0_380 = 3812 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:27 (Pym 100, 12988). -/
def v0_381 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Epsilon, .Tau, .Alpha, .Kappa, .Tau, .Alpha, .Iota],
    [.Delta, .Eta, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_381_pair : verseCount .Greek v0_381 = 100 ∧ verseTotal .Greek v0_381 = 12988 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:28 (Pym 94, 13157). -/
def v0_382 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Xi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_382_pair : verseCount .Greek v0_382 = 94 ∧ verseTotal .Greek v0_382 = 13157 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:29 (Pym 93, 10715). -/
def v0_383 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_383_pair : verseCount .Greek v0_383 = 93 ∧ verseTotal .Greek v0_383 = 10715 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:30 (Pym 31, 2991). -/
def v0_384 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Iota, .Nu, .Delta, .Upsilon, .Nu, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu]
  ]
theorem v0_384_pair : verseCount .Greek v0_384 = 31 ∧ verseTotal .Greek v0_384 = 2991 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:31 (Pym 68, 11622). -/
def v0_385 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omega],
    [.Nu, .Eta],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_385_pair : verseCount .Greek v0_385 = 68 ∧ verseTotal .Greek v0_385 = 11622 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:32 (Pym 104, 10856). -/
def v0_386 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Theta, .Eta, .Rho, .Iota, .Omicron, .Mu, .Alpha, .Chi, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Tau, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_386_pair : verseCount .Greek v0_386 = 104 ∧ verseTotal .Greek v0_386 = 10856 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:33 (Pym 41, 3235). -/
def v0_387 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Phi, .Theta, .Epsilon, .Iota, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Theta, .Eta],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Alpha],
    [.Omicron, .Mu, .Iota, .Lambda, .Iota, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Alpha, .Iota]
  ]
theorem v0_387_pair : verseCount .Greek v0_387 = 41 ∧ verseTotal .Greek v0_387 = 3235 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:34 (Pym 77, 9093). -/
def v0_388 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Nu, .Eta, .Psi, .Alpha, .Tau, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Rho, .Omicron, .Pi, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Alpha, .Lambda, .Omega]
  ]
theorem v0_388_pair : verseCount .Greek v0_388 = 77 ∧ verseTotal .Greek v0_388 = 9093 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:35 (Pym 52, 6117). -/
def v0_389 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Delta, .Epsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v0_389_pair : verseCount .Greek v0_389 = 52 ∧ verseTotal .Greek v0_389 = 6117 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:36 (Pym 41, 4887). -/
def v0_390 : VerseOf .Greek := [
    [.Alpha, .Phi, .Rho, .Omega, .Nu],
    [.Sigma, .Upsilon],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta]
  ]
theorem v0_390_pair : verseCount .Greek v0_390 = 41 ∧ verseTotal .Greek v0_390 = 4887 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:37 (Pym 84, 10251). -/
def v0_391 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Nu],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Upsilon, .Chi, .Omicron, .Iota],
    [.Sigma, .Iota, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Iota, .Pi, .Omega, .Nu]
  ]
theorem v0_391_pair : verseCount .Greek v0_391 = 84 ∧ verseTotal .Greek v0_391 = 10251 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:38 (Pym 65, 10596). -/
def v0_392 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v0_392_pair : verseCount .Greek v0_392 = 65 ∧ verseTotal .Greek v0_392 = 10596 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:39 (Pym 82, 9648). -/
def v0_393 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Kappa, .Tau, .Eta, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Pi, .Tau, .Eta, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Epsilon],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu]
  ]
theorem v0_393_pair : verseCount .Greek v0_393 = 82 ∧ verseTotal .Greek v0_393 = 9648 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:40 (Pym 83, 9545). -/
def v0_394 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Eta],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omega, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Eta],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Omega, .Nu]
  ]
theorem v0_394_pair : verseCount .Greek v0_394 = 83 ∧ verseTotal .Greek v0_394 = 9545 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:41 (Pym 78, 5570). -/
def v0_395 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Sigma, .Tau, .Eta, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta]
  ]
theorem v0_395_pair : verseCount .Greek v0_395 = 78 ∧ verseTotal .Greek v0_395 = 5570 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:42 (Pym 62, 7709). -/
def v0_396 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Phi, .Theta, .Omicron, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha]
  ]
theorem v0_396_pair : verseCount .Greek v0_396 = 62 ∧ verseTotal .Greek v0_396 = 7709 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:43 (Pym 69, 3815). -/
def v0_397 : VerseOf .Greek := [
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Tau, .Iota, .Mu, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota]
  ]
theorem v0_397_pair : verseCount .Greek v0_397 = 69 ∧ verseTotal .Greek v0_397 = 3815 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:44 (Pym 81, 11201). -/
def v0_398 : VerseOf .Greek := [
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Omicron, .Nu]
  ]
theorem v0_398_pair : verseCount .Greek v0_398 = 81 ∧ verseTotal .Greek v0_398 = 11201 := ⟨rfl, rfl⟩

/-- 1 Corinthians 15:45 (Pym 86, 12589). -/
def v0_399 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Zeta, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Alpha, .Mu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu]
  ]
theorem v0_399_pair : verseCount .Greek v0_399 = 86 ∧ verseTotal .Greek v0_399 = 12589 := ⟨rfl, rfl⟩
