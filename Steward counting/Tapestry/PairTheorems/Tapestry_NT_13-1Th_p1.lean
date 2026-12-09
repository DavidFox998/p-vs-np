/-!
# The Tapestry — NT 13-1Th, part 1 of 1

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


/-- 1 Thessalonians 1:1 (Pym 99, 11672). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Lambda, .Omicron, .Upsilon, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 99 ∧ verseTotal .Greek v0_0 = 11672 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:2 (Pym 85, 14517). -/
def v0_1 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omega, .SigmaFinal]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 85 ∧ verseTotal .Greek v0_1 = 14517 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:3 (Pym 133, 19164). -/
def v0_2 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 133 ∧ verseTotal .Greek v0_2 = 19164 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:4 (Pym 45, 4357). -/
def v0_3 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Omicron, .Gamma, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 45 ∧ verseTotal .Greek v0_3 = 4357 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:5 (Pym 135, 11532). -/
def v0_4 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Phi, .Omicron, .Rho, .Iota, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Iota, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 135 ∧ verseTotal .Greek v0_4 = 11532 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:6 (Pym 93, 8990). -/
def v0_5 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 93 ∧ verseTotal .Greek v0_5 = 8990 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:7 (Pym 66, 7346). -/
def v0_6 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 66 ∧ verseTotal .Greek v0_6 = 7346 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:8 (Pym 136, 16051). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Xi, .Eta, .Chi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Chi, .Alpha, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 136 ∧ verseTotal .Greek v0_7 = 16051 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:9 (Pym 125, 16322). -/
def v0_8 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Sigma, .Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Zeta, .Omega, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omega]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 125 ∧ verseTotal .Greek v0_8 = 16322 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 1:10 (Pym 99, 12203). -/
def v0_9 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Rho, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 99 ∧ verseTotal .Greek v0_9 = 12203 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:1 (Pym 62, 6128). -/
def v0_10 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Omicron, .Delta, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Nu, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 62 ∧ verseTotal .Greek v0_10 = 6128 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:2 (Pym 123, 13933). -/
def v0_11 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Pi, .Alpha, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Alpha, .Gamma, .Omega, .Nu, .Iota]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 123 ∧ verseTotal .Greek v0_11 = 13933 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:3 (Pym 55, 5069). -/
def v0_12 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Lambda, .Omega]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 55 ∧ verseTotal .Greek v0_12 = 5069 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:4 (Pym 126, 16355). -/
def v0_13 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Mu, .Epsilon, .Theta, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 126 ∧ verseTotal .Greek v0_13 = 16355 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:5 (Pym 81, 7884). -/
def v0_14 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Omicron, .Lambda, .Alpha, .Kappa, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 81 ∧ verseTotal .Greek v0_14 = 7884 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:6 (Pym 49, 8588). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 49 ∧ verseTotal .Greek v0_15 = 8588 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:7 (Pym 97, 11218). -/
def v0_16 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Beta, .Alpha, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Eta, .Pi, .Iota, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Pi, .Eta],
    [.Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 97 ∧ verseTotal .Greek v0_16 = 11218 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:8 (Pym 117, 14345). -/
def v0_17 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Mu, .Epsilon, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 117 ∧ verseTotal .Greek v0_17 = 14345 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:9 (Pym 133, 13063). -/
def v0_18 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Chi, .Theta, .Omicron, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Eta, .Rho, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 133 ∧ verseTotal .Greek v0_18 = 13063 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:10 (Pym 78, 10027). -/
def v0_19 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Omicron, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 78 ∧ verseTotal .Greek v0_19 = 10027 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:11 (Pym 47, 6639). -/
def v0_20 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 47 ∧ verseTotal .Greek v0_20 = 6639 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:12 (Pym 125, 13441). -/
def v0_21 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 125 ∧ verseTotal .Greek v0_21 = 13441 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:13 (Pym 175, 21025). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 175 ∧ verseTotal .Greek v0_22 = 21025 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:14 (Pym 154, 24670). -/
def v0_23 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Upsilon, .Lambda, .Epsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 154 ∧ verseTotal .Greek v0_23 = 24670 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:15 (Pym 110, 14813). -/
def v0_24 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Omega, .Xi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega],
    [.Mu, .Eta],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 110 ∧ verseTotal .Greek v0_24 = 14813 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:16 (Pym 110, 14709). -/
def v0_25 : VerseOf .Greek := [
    [.Kappa, .Omega, .Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 110 ∧ verseTotal .Greek v0_25 = 14709 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:17 (Pym 122, 15945). -/
def v0_26 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Pi, .Omicron, .Rho, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Tau, .Epsilon, .Rho, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 122 ∧ verseTotal .Greek v0_26 = 15945 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:18 (Pym 77, 6060). -/
def v0_27 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Omicron, .Psi, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 77 ∧ verseTotal .Greek v0_27 = 6060 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:19 (Pym 95, 14200). -/
def v0_28 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Eta],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 95 ∧ verseTotal .Greek v0_28 = 14200 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 2:20 (Pym 29, 3051). -/
def v0_29 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 29 ∧ verseTotal .Greek v0_29 = 3051 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:1 (Pym 56, 3922). -/
def v0_30 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Iota]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 56 ∧ verseTotal .Greek v0_30 = 3922 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:2 (Pym 124, 16887). -/
def v0_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 124 ∧ verseTotal .Greek v0_31 = 16887 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:3 (Pym 70, 6856). -/
def v0_32 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 70 ∧ verseTotal .Greek v0_32 = 6856 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:4 (Pym 80, 5508). -/
def v0_33 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Theta, .Lambda, .Iota, .Beta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 80 ∧ verseTotal .Greek v0_33 = 5508 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:5 (Pym 109, 13922). -/
def v0_34 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Sigma, .Tau, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 109 ∧ verseTotal .Greek v0_34 = 13922 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:6 (Pym 157, 14756). -/
def v0_35 : VerseOf .Greek := [
    [.Alpha, .Rho, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Omicron, .Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 157 ∧ verseTotal .Greek v0_35 = 14756 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:7 (Pym 78, 9012). -/
def v0_36 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 78 ∧ verseTotal .Greek v0_36 = 9012 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:8 (Pym 33, 4716). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Zeta, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 33 ∧ verseTotal .Greek v0_37 = 4716 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:9 (Pym 99, 12732). -/
def v0_38 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Tau, .Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 99 ∧ verseTotal .Greek v0_38 = 12732 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:10 (Pym 100, 13151). -/
def v0_39 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 100 ∧ verseTotal .Greek v0_39 = 13151 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:11 (Pym 73, 9176). -/
def v0_40 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 73 ∧ verseTotal .Greek v0_40 = 9176 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:12 (Pym 88, 6838). -/
def v0_41 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 88 ∧ verseTotal .Greek v0_41 = 6838 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 3:13 (Pym 128, 18950). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Sigma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 128 ∧ verseTotal .Greek v0_42 = 18950 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:1 (Pym 155, 17331). -/
def v0_43 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 155 ∧ verseTotal .Greek v0_43 = 17331 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:2 (Pym 54, 5387). -/
def v0_44 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 54 ∧ verseTotal .Greek v0_44 = 5387 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:3 (Pym 66, 7768). -/
def v0_45 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 66 ∧ verseTotal .Greek v0_45 = 7768 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:4 (Pym 55, 6502). -/
def v0_46 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Mu, .Eta]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 55 ∧ verseTotal .Greek v0_46 = 6502 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:5 (Pym 51, 2876). -/
def v0_47 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Pi, .Epsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 51 ∧ verseTotal .Greek v0_47 = 2876 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:6 (Pym 129, 13696). -/
def v0_48 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Epsilon, .Iota, .Pi, .Alpha, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 129 ∧ verseTotal .Greek v0_48 = 13696 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:7 (Pym 46, 3102). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omega]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 46 ∧ verseTotal .Greek v0_49 = 3102 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:8 (Pym 84, 9202). -/
def v0_50 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .Gamma, .Alpha, .Rho, .Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Theta, .Epsilon, .Tau, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 84 ∧ verseTotal .Greek v0_50 = 9202 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:9 (Pym 91, 9366). -/
def v0_51 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Kappa, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 91 ∧ verseTotal .Greek v0_51 = 9366 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:10 (Pym 100, 9409). -/
def v0_52 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Iota, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 100 ∧ verseTotal .Greek v0_52 = 9409 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:11 (Pym 91, 8514). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Tau, .Iota, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Sigma, .Upsilon, .Chi, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 91 ∧ verseTotal .Greek v0_53 = 8514 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:12 (Pym 55, 7700). -/
def v0_54 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Upsilon, .Sigma, .Chi, .Eta, .Mu, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 55 ∧ verseTotal .Greek v0_54 = 7700 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:13 (Pym 91, 9108). -/
def v0_55 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Iota, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Lambda, .Upsilon, .Pi, .Eta, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 91 ∧ verseTotal .Greek v0_55 = 9108 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:14 (Pym 91, 10881). -/
def v0_56 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Xi, .Epsilon, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 91 ∧ verseTotal .Greek v0_56 = 10881 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:15 (Pym 114, 13696). -/
def v0_57 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Phi, .Theta, .Alpha, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 114 ∧ verseTotal .Greek v0_57 = 13696 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:16 (Pym 117, 13862). -/
def v0_58 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Rho, .Chi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Lambda, .Pi, .Iota, .Gamma, .Gamma, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 117 ∧ verseTotal .Greek v0_58 = 13862 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:17 (Pym 127, 13722). -/
def v0_59 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Zeta, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Nu],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 127 ∧ verseTotal .Greek v0_59 = 13722 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 4:18 (Pym 42, 4995). -/
def v0_60 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 42 ∧ verseTotal .Greek v0_60 = 4995 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:1 (Pym 60, 9286). -/
def v0_61 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 60 ∧ verseTotal .Greek v0_61 = 9286 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:2 (Pym 63, 9211). -/
def v0_62 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Omega, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 63 ∧ verseTotal .Greek v0_62 = 9211 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:3 (Pym 105, 13655). -/
def v0_63 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Iota, .Phi, .Nu, .Iota, .Delta, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Omicron, .Lambda, .Epsilon, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Eta],
    [.Omega, .Delta, .Iota, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Sigma, .Tau, .Rho, .Iota],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Phi, .Upsilon, .Gamma, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 105 ∧ verseTotal .Greek v0_63 = 13655 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:4 (Pym 59, 5814). -/
def v0_64 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Sigma, .Kappa, .Omicron, .Tau, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Eta]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 59 ∧ verseTotal .Greek v0_64 = 5814 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:5 (Pym 65, 8709). -/
def v0_65 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 65 ∧ verseTotal .Greek v0_65 = 8709 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:6 (Pym 52, 6079). -/
def v0_66 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Eta, .Phi, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 52 ∧ verseTotal .Greek v0_66 = 6079 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:7 (Pym 65, 6711). -/
def v0_67 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 65 ∧ verseTotal .Greek v0_67 = 6711 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:8 (Pym 88, 8982). -/
def v0_68 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Eta, .Phi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Theta, .Omega, .Rho, .Alpha, .Kappa, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 88 ∧ verseTotal .Greek v0_68 = 8982 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:9 (Pym 82, 9878). -/
def v0_69 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 82 ∧ verseTotal .Greek v0_69 = 9878 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:10 (Pym 70, 9281). -/
def v0_70 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Gamma, .Rho, .Eta, .Gamma, .Omicron, .Rho, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Zeta, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 70 ∧ verseTotal .Greek v0_70 = 9281 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:11 (Pym 60, 4273). -/
def v0_71 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 60 ∧ verseTotal .Greek v0_71 = 4273 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:12 (Pym 93, 13270). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Omega, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Pi, .Iota, .Omega, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 93 ∧ verseTotal .Greek v0_72 = 13270 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:13 (Pym 72, 7564). -/
def v0_73 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 72 ∧ verseTotal .Greek v0_73 = 7564 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:14 (Pym 115, 15389). -/
def v0_74 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Tau, .Alpha, .Kappa, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Psi, .Upsilon, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 115 ∧ verseTotal .Greek v0_74 = 15389 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:15 (Pym 82, 7770). -/
def v0_75 : VerseOf .Greek := [
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 82 ∧ verseTotal .Greek v0_75 = 7770 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:16 (Pym 14, 1827). -/
def v0_76 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 14 ∧ verseTotal .Greek v0_76 = 1827 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:17 (Pym 22, 3115). -/
def v0_77 : VerseOf .Greek := [
    [.Alpha, .Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Iota, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 22 ∧ verseTotal .Greek v0_77 = 3115 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:18 (Pym 57, 7862). -/
def v0_78 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 57 ∧ verseTotal .Greek v0_78 = 7862 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:19 (Pym 18, 2006). -/
def v0_79 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Beta, .Epsilon, .Nu, .Nu, .Upsilon, .Tau, .Epsilon]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 18 ∧ verseTotal .Greek v0_79 = 2006 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:20 (Pym 23, 2241). -/
def v0_80 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 23 ∧ verseTotal .Greek v0_80 = 2241 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:21 (Pym 32, 2680). -/
def v0_81 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 32 ∧ verseTotal .Greek v0_81 = 2680 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:22 (Pym 30, 3224). -/
def v0_82 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 30 ∧ verseTotal .Greek v0_82 = 3224 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:23 (Pym 136, 17889). -/
def v0_83 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Mu, .Epsilon, .Mu, .Pi, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Theta, .Epsilon, .Iota, .Eta]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 136 ∧ verseTotal .Greek v0_83 = 17889 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:24 (Pym 28, 3156). -/
def v0_84 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 28 ∧ verseTotal .Greek v0_84 = 3156 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:25 (Pym 26, 3387). -/
def v0_85 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 26 ∧ verseTotal .Greek v0_85 = 3387 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:26 (Pym 41, 5277). -/
def v0_86 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Iota, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 41 ∧ verseTotal .Greek v0_86 = 5277 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:27 (Pym 62, 6808). -/
def v0_87 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Omicron, .Rho, .Kappa, .Iota, .Zeta, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 62 ∧ verseTotal .Greek v0_87 = 6808 := ⟨rfl, rfl⟩

/-- 1 Thessalonians 5:28 (Pym 38, 7299). -/
def v0_88 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 38 ∧ verseTotal .Greek v0_88 = 7299 := ⟨rfl, rfl⟩
