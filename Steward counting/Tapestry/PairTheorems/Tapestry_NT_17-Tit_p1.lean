/-!
# The Tapestry — NT 17-Tit, part 1 of 1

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


/-- Titus 1:1 (Pym 96, 11133). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 96 ∧ verseTotal .Greek v0_0 = 11133 := ⟨rfl, rfl⟩

/-- Titus 1:2 (Pym 60, 8466). -/
def v0_1 : VerseOf .Greek := [
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Alpha, .Psi, .Epsilon, .Upsilon, .Delta, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Chi, .Rho, .Omicron, .Nu, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omega, .Nu]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 60 ∧ verseTotal .Greek v0_1 = 8466 := ⟨rfl, rfl⟩

/-- Titus 1:3 (Pym 92, 11744). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Eta, .Rho, .Upsilon, .Gamma, .Mu, .Alpha, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Theta, .Eta, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 92 ∧ verseTotal .Greek v0_2 = 11744 := ⟨rfl, rfl⟩

/-- Titus 1:4 (Pym 87, 13090). -/
def v0_3 : VerseOf .Greek := [
    [.Tau, .Iota, .Tau, .Omega],
    [.Gamma, .Nu, .Eta, .Sigma, .Iota, .Omega],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 87 ∧ verseTotal .Greek v0_3 = 13090 := ⟨rfl, rfl⟩

/-- Titus 1:5 (Pym 104, 11787). -/
def v0_4 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Rho, .Eta, .Tau, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Delta, .Iota, .Omicron, .Rho, .Theta, .Omega, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Iota, .Epsilon, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 104 ∧ verseTotal .Greek v0_4 = 11787 := ⟨rfl, rfl⟩

/-- Titus 1:6 (Pym 81, 8722). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Iota, .Alpha],
    [.Alpha, .Sigma, .Omega, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Kappa, .Tau, .Alpha]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 81 ∧ verseTotal .Greek v0_5 = 8722 := ⟨rfl, rfl⟩

/-- Titus 1:7 (Pym 97, 6716). -/
def v0_6 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Theta, .Alpha, .Delta, .Eta],
    [.Mu, .Eta],
    [.Omicron, .Rho, .Gamma, .Iota, .Lambda, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Nu, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Lambda, .Eta, .Kappa, .Tau, .Eta, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Kappa, .Epsilon, .Rho, .Delta, .Eta]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 97 ∧ verseTotal .Greek v0_6 = 6716 := ⟨rfl, rfl⟩

/-- Titus 1:8 (Pym 48, 4304). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Iota, .Lambda, .Omicron, .Xi, .Epsilon, .Nu, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Eta]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 48 ∧ verseTotal .Greek v0_7 = 4304 := ⟨rfl, rfl⟩

/-- Titus 1:9 (Pym 116, 11257). -/
def v0_8 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Tau, .Eta],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 116 ∧ verseTotal .Greek v0_8 = 11257 := ⟨rfl, rfl⟩

/-- Titus 1:10 (Pym 75, 5694). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Kappa, .Tau, .Omicron, .Iota],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Epsilon, .Nu, .Alpha, .Pi, .Alpha, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 75 ∧ verseTotal .Greek v0_9 = 5694 := ⟨rfl, rfl⟩

/-- Titus 1:11 (Pym 84, 8801). -/
def v0_10 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Mu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Tau, .Rho, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Rho, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 84 ∧ verseTotal .Greek v0_10 = 8801 := ⟨rfl, rfl⟩

/-- Titus 1:12 (Pym 71, 8751). -/
def v0_11 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Eta, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Epsilon, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Alpha],
    [.Theta, .Eta, .Rho, .Iota, .Alpha],
    [.Gamma, .Alpha, .Sigma, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Rho, .Gamma, .Alpha, .Iota]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 71 ∧ verseTotal .Greek v0_11 = 8751 := ⟨rfl, rfl⟩

/-- Titus 1:13 (Pym 77, 9077). -/
def v0_12 : VerseOf .Greek := [
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Tau, .Omicron, .Mu, .Omega, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 77 ∧ verseTotal .Greek v0_12 = 9077 := ⟨rfl, rfl⟩

/-- Titus 1:14 (Pym 73, 8582). -/
def v0_13 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Upsilon, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 73 ∧ verseTotal .Greek v0_13 = 8582 := ⟨rfl, rfl⟩

/-- Titus 1:15 (Pym 104, 8354). -/
def v0_14 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Mu, .Iota, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Mu, .Iota, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 104 ∧ verseTotal .Greek v0_14 = 8354 := ⟨rfl, rfl⟩

/-- Titus 1:16 (Pym 97, 6207). -/
def v0_15 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota],
    [.Beta, .Delta, .Epsilon, .Lambda, .Upsilon, .Kappa, .Tau, .Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Alpha, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 97 ∧ verseTotal .Greek v0_15 = 6207 := ⟨rfl, rfl⟩

/-- Titus 2:1 (Pym 38, 2707). -/
def v0_16 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha],
    [.Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 38 ∧ verseTotal .Greek v0_16 = 2707 := ⟨rfl, rfl⟩

/-- Titus 2:2 (Pym 73, 8954). -/
def v0_17 : VerseOf .Greek := [
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Nu, .Eta, .Phi, .Alpha, .Lambda, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Sigma, .Epsilon, .Mu, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Upsilon, .Gamma, .Iota, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Eta],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 73 ∧ verseTotal .Greek v0_17 = 8954 := ⟨rfl, rfl⟩

/-- Titus 2:3 (Pym 93, 11406). -/
def v0_18 : VerseOf .Greek := [
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Omicron, .Iota, .Nu, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega],
    [.Delta, .Epsilon, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 93 ∧ verseTotal .Greek v0_18 = 11406 := ⟨rfl, rfl⟩

/-- Titus 2:4 (Pym 47, 6661). -/
def v0_19 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Iota, .Zeta, .Omega, .Sigma, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Alpha, .Nu, .Delta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 47 ∧ verseTotal .Greek v0_19 = 6661 := ⟨rfl, rfl⟩

/-- Titus 2:5 (Pym 89, 9557). -/
def v0_20 : VerseOf .Greek := [
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Nu, .Alpha, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 89 ∧ verseTotal .Greek v0_20 = 9557 := ⟨rfl, rfl⟩

/-- Titus 2:6 (Pym 38, 7634). -/
def v0_21 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 38 ∧ verseTotal .Greek v0_21 = 7634 := ⟨rfl, rfl⟩

/-- Titus 2:7 (Pym 73, 7992). -/
def v0_22 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha],
    [.Alpha, .Phi, .Theta, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Sigma, .Epsilon, .Mu, .Nu, .Omicron, .Tau, .Eta, .Tau, .Alpha]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 73 ∧ verseTotal .Greek v0_22 = 7992 := ⟨rfl, rfl⟩

/-- Titus 2:8 (Pym 71, 7606). -/
def v0_23 : VerseOf .Greek := [
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Upsilon, .Gamma, .Iota, .Eta],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Epsilon, .Xi],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 71 ∧ verseTotal .Greek v0_23 = 7606 := ⟨rfl, rfl⟩

/-- Titus 2:9 (Pym 70, 7045). -/
def v0_24 : VerseOf .Greek := [
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 70 ∧ verseTotal .Greek v0_24 = 7045 := ⟨rfl, rfl⟩

/-- Titus 2:10 (Pym 103, 10869). -/
def v0_25 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Nu, .Omicron, .Sigma, .Phi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 103 ∧ verseTotal .Greek v0_25 = 10869 := ⟨rfl, rfl⟩

/-- Titus 2:11 (Pym 45, 6275). -/
def v0_26 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 45 ∧ verseTotal .Greek v0_26 = 6275 := ⟨rfl, rfl⟩

/-- Titus 2:12 (Pym 109, 13571). -/
def v0_27 : VerseOf .Greek := [
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Epsilon, .Beta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Sigma, .Epsilon, .Beta, .Omega, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 109 ∧ verseTotal .Greek v0_27 = 13571 := ⟨rfl, rfl⟩

/-- Titus 2:13 (Pym 91, 10386). -/
def v0_28 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 91 ∧ verseTotal .Greek v0_28 = 10386 := ⟨rfl, rfl⟩

/-- Titus 2:14 (Pym 101, 13028). -/
def v0_29 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Eta, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Eta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Zeta, .Eta, .Lambda, .Omega, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 101 ∧ verseTotal .Greek v0_29 = 13028 := ⟨rfl, rfl⟩

/-- Titus 2:15 (Pym 69, 6445). -/
def v0_30 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Tau, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .Tau, .Omega]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 69 ∧ verseTotal .Greek v0_30 = 6445 := ⟨rfl, rfl⟩

/-- Titus 3:1 (Pym 85, 8622). -/
def v0_31 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Mu, .Iota, .Mu, .Nu, .Eta, .Sigma, .Kappa, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Iota, .Theta, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 85 ∧ verseTotal .Greek v0_31 = 8622 := ⟨rfl, rfl⟩

/-- Titus 3:2 (Pym 83, 8310). -/
def v0_32 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 83 ∧ verseTotal .Greek v0_32 = 8310 := ⟨rfl, rfl⟩

/-- Titus 3:3 (Pym 133, 11570). -/
def v0_33 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Eta, .Tau, .Omicron, .Iota],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Delta, .Omicron, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Theta, .Omicron, .Nu, .Omega],
    [.Delta, .Iota, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Upsilon, .Gamma, .Eta, .Tau, .Omicron, .Iota],
    [.Mu, .Iota, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 133 ∧ verseTotal .Greek v0_33 = 11570 := ⟨rfl, rfl⟩

/-- Titus 3:4 (Pym 55, 8287). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Phi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 55 ∧ verseTotal .Greek v0_34 = 8287 := ⟨rfl, rfl⟩

/-- Titus 3:5 (Pym 123, 13750). -/
def v0_35 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Lambda, .Omicron, .Upsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Kappa, .Alpha, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 123 ∧ verseTotal .Greek v0_35 = 13750 := ⟨rfl, rfl⟩

/-- Titus 3:6 (Pym 52, 9473). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Chi, .Epsilon, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 52 ∧ verseTotal .Greek v0_36 = 9473 := ⟨rfl, rfl⟩

/-- Titus 3:7 (Pym 69, 7609). -/
def v0_37 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 69 ∧ verseTotal .Greek v0_37 = 7609 := ⟨rfl, rfl⟩

/-- Titus 3:8 (Pym 139, 17505). -/
def v0_38 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Epsilon, .Beta, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Tau, .Iota, .Zeta, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Phi, .Epsilon, .Lambda, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 139 ∧ verseTotal .Greek v0_38 = 17505 := ⟨rfl, rfl⟩

/-- Titus 3:9 (Pym 89, 7331). -/
def v0_39 : VerseOf .Greek := [
    [.Mu, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Chi, .Alpha, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 89 ∧ verseTotal .Greek v0_39 = 7331 := ⟨rfl, rfl⟩

/-- Titus 3:10 (Pym 53, 4826). -/
def v0_40 : VerseOf .Greek := [
    [.Alpha, .Iota, .Rho, .Epsilon, .Tau, .Iota, .Kappa, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 53 ∧ verseTotal .Greek v0_40 = 4826 := ⟨rfl, rfl⟩

/-- Titus 3:11 (Pym 56, 7133). -/
def v0_41 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Iota],
    [.Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 56 ∧ verseTotal .Greek v0_41 = 7133 := ⟨rfl, rfl⟩

/-- Titus 3:12 (Pym 89, 8309). -/
def v0_42 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Eta],
    [.Tau, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Iota, .Kappa, .Omicron, .Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Kappa, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 89 ∧ verseTotal .Greek v0_42 = 8309 := ⟨rfl, rfl⟩

/-- Titus 3:13 (Pym 62, 6180). -/
def v0_43 : VerseOf .Greek := [
    [.Zeta, .Eta, .Nu, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Pi, .Epsilon, .Mu, .Psi, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Iota, .Pi, .Eta]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 62 ∧ verseTotal .Greek v0_43 = 6180 := ⟨rfl, rfl⟩

/-- Titus 3:14 (Pym 85, 8375). -/
def v0_44 : VerseOf .Greek := [
    [.Mu, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .Iota]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 85 ∧ verseTotal .Greek v0_44 = 8375 := ⟨rfl, rfl⟩

/-- Titus 3:15 (Pym 79, 10270). -/
def v0_45 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Pi, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 79 ∧ verseTotal .Greek v0_45 = 10270 := ⟨rfl, rfl⟩
