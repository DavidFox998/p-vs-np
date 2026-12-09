/-!
# The Tapestry — NT 14-2Th, part 1 of 1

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


/-- 2 Thessalonians 1:1 (Pym 85, 10947). -/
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
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 85 ∧ verseTotal .Greek v0_0 = 10947 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:2 (Pym 52, 6408). -/
def v0_1 : VerseOf .Greek := [
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 52 ∧ verseTotal .Greek v0_1 = 6408 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:3 (Pym 137, 17928). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 137 ∧ verseTotal .Greek v0_2 = 17928 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:4 (Pym 132, 18026). -/
def v0_3 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 132 ∧ verseTotal .Greek v0_3 = 18026 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:5 (Pym 88, 10193). -/
def v0_4 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Xi, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 88 ∧ verseTotal .Greek v0_4 = 10193 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:6 (Pym 54, 5209). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Nu, .Tau, .Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 54 ∧ verseTotal .Greek v0_5 = 5209 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:7 (Pym 95, 12093). -/
def v0_6 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 95 ∧ verseTotal .Greek v0_6 = 12093 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:8 (Pym 94, 11687). -/
def v0_7 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Phi, .Lambda, .Omicron, .Gamma, .Iota],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omicron, .Sigma, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 94 ∧ verseTotal .Greek v0_7 = 11687 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:9 (Pym 82, 11214). -/
def v0_8 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Eta, .Nu],
    [.Tau, .Iota, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Lambda, .Epsilon, .Theta, .Rho, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 82 ∧ verseTotal .Greek v0_8 = 11214 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:10 (Pym 121, 11730). -/
def v0_9 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 121 ∧ verseTotal .Greek v0_9 = 11730 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:11 (Pym 123, 15231). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Xi, .Iota, .Omega, .Sigma, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Eta],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 123 ∧ verseTotal .Greek v0_10 = 15231 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 1:12 (Pym 102, 15303). -/
def v0_11 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 102 ∧ verseTotal .Greek v0_11 = 15303 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:1 (Pym 88, 14156). -/
def v0_12 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Omega, .Tau, .Omega, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 88 ∧ verseTotal .Greek v0_12 = 14156 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:2 (Pym 130, 15268). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Theta, .Rho, .Omicron, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 130 ∧ verseTotal .Greek v0_13 = 15268 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:3 (Pym 110, 11564). -/
def v0_14 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Alpha, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 110 ∧ verseTotal .Greek v0_14 = 11564 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:4 (Pym 121, 10917). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Nu, .Tau, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta],
    [.Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Mu, .Alpha],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 121 ∧ verseTotal .Greek v0_15 = 10917 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:5 (Pym 44, 5744). -/
def v0_16 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 44 ∧ verseTotal .Greek v0_16 = 5744 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:6 (Pym 59, 8185). -/
def v0_17 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omicron, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 59 ∧ verseTotal .Greek v0_17 = 8185 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:7 (Pym 71, 7700). -/
def v0_18 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Chi, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 71 ∧ verseTotal .Greek v0_18 = 7700 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:8 (Pym 117, 14319). -/
def v0_19 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 117 ∧ verseTotal .Greek v0_19 = 14319 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:9 (Pym 78, 7682). -/
def v0_20 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 78 ∧ verseTotal .Greek v0_20 = 7682 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:10 (Pym 91, 8779). -/
def v0_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta],
    [.Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 91 ∧ verseTotal .Greek v0_21 = 8779 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:11 (Pym 71, 8725). -/
def v0_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Epsilon, .Mu, .Pi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 71 ∧ verseTotal .Greek v0_22 = 8725 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:12 (Pym 66, 5826). -/
def v0_23 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Iota, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 66 ∧ verseTotal .Greek v0_23 = 5826 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:13 (Pym 144, 16854). -/
def v0_24 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 144 ∧ verseTotal .Greek v0_24 = 16854 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:14 (Pym 80, 10068). -/
def v0_25 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 80 ∧ verseTotal .Greek v0_25 = 10068 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:15 (Pym 87, 8214). -/
def v0_26 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Chi, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 87 ∧ verseTotal .Greek v0_26 = 8214 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:16 (Pym 108, 11137). -/
def v0_27 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 108 ∧ verseTotal .Greek v0_27 = 11137 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 2:17 (Pym 59, 6448). -/
def v0_28 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 59 ∧ verseTotal .Greek v0_28 = 6448 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:1 (Pym 85, 9998). -/
def v0_29 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Rho, .Epsilon, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Xi, .Alpha, .Zeta, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 85 ∧ verseTotal .Greek v0_29 = 9998 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:2 (Pym 62, 10040). -/
def v0_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Rho, .Upsilon, .Sigma, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Tau, .Omicron, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 62 ∧ verseTotal .Greek v0_30 = 10040 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:3 (Pym 57, 6644). -/
def v0_31 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 57 ∧ verseTotal .Greek v0_31 = 6644 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:4 (Pym 63, 4909). -/
def v0_32 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 63 ∧ verseTotal .Greek v0_32 = 4909 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:5 (Pym 79, 9994). -/
def v0_33 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 79 ∧ verseTotal .Greek v0_33 = 9994 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:6 (Pym 151, 16712). -/
def v0_34 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Tau, .Alpha, .Kappa, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Sigma, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 151 ∧ verseTotal .Greek v0_34 = 16712 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:7 (Pym 56, 5306). -/
def v0_35 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Iota, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Tau, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 56 ∧ verseTotal .Greek v0_35 = 5306 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:8 (Pym 101, 10804). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Nu],
    [.Kappa, .Omicron, .Pi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Chi, .Theta, .Omega],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 101 ∧ verseTotal .Greek v0_36 = 10804 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:9 (Pym 68, 8462). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Delta, .Omega, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Iota, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 68 ∧ verseTotal .Greek v0_37 = 8462 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:10 (Pym 79, 6930). -/
def v0_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Rho, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Tau, .Omega]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 79 ∧ verseTotal .Greek v0_38 = 6930 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:11 (Pym 79, 7361). -/
def v0_39 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Tau, .Alpha, .Kappa, .Tau, .Omega, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 79 ∧ verseTotal .Greek v0_39 = 7361 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:12 (Pym 108, 13317). -/
def v0_40 : VerseOf .Greek := [
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Eta, .Sigma, .Upsilon, .Chi, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 108 ∧ verseTotal .Greek v0_40 = 13317 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:13 (Pym 39, 3208). -/
def v0_41 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 39 ∧ verseTotal .Greek v0_41 = 3208 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:14 (Pym 90, 12633). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Mu, .Iota, .Gamma, .Nu, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu, .Tau, .Rho, .Alpha, .Pi, .Eta]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 90 ∧ verseTotal .Greek v0_42 = 12633 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:15 (Pym 43, 5029). -/
def v0_43 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 43 ∧ verseTotal .Greek v0_43 = 5029 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:16 (Pym 83, 10989). -/
def v0_44 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Rho, .Omicron, .Pi, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 83 ∧ verseTotal .Greek v0_44 = 10989 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:17 (Pym 62, 8168). -/
def v0_45 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta],
    [.Chi, .Epsilon, .Iota, .Rho, .Iota],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Omega]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 62 ∧ verseTotal .Greek v0_45 = 8168 := ⟨rfl, rfl⟩

/-- 2 Thessalonians 3:18 (Pym 45, 8872). -/
def v0_46 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 45 ∧ verseTotal .Greek v0_46 = 8872 := ⟨rfl, rfl⟩
