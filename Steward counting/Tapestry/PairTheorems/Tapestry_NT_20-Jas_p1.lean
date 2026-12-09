/-!
# The Tapestry — NT 20-Jas, part 1 of 1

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


/-- James 1:1 (Pym 77, 10362). -/
def v0_0 : VerseOf .Greek := [
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Omicron, .Rho, .Alpha],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 77 ∧ verseTotal .Greek v0_0 = 10362 := ⟨rfl, rfl⟩

/-- James 1:2 (Pym 61, 5078). -/
def v0_1 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Eta, .Gamma, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_1_pair : verseCount .Greek v0_1 = 61 ∧ verseTotal .Greek v0_1 = 5078 := ⟨rfl, rfl⟩

/-- James 1:3 (Pym 58, 7646). -/
def v0_2 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 58 ∧ verseTotal .Greek v0_2 = 7646 := ⟨rfl, rfl⟩

/-- James 1:4 (Pym 70, 4928). -/
def v0_3 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Eta, .Tau, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 70 ∧ verseTotal .Greek v0_3 = 4928 := ⟨rfl, rfl⟩

/-- James 1:5 (Pym 94, 11332). -/
def v0_4 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Iota, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Lambda, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Nu, .Epsilon, .Iota, .Delta, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 94 ∧ verseTotal .Greek v0_4 = 11332 := ⟨rfl, rfl⟩

/-- James 1:6 (Pym 97, 8040). -/
def v0_5 : VerseOf .Greek := [
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Omicron, .Iota, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Lambda, .Upsilon, .Delta, .Omega, .Nu, .Iota],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Iota, .Pi, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 97 ∧ verseTotal .Greek v0_5 = 8040 := ⟨rfl, rfl⟩

/-- James 1:7 (Pym 53, 6722). -/
def v0_6 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Iota, .Epsilon, .Sigma, .Theta, .Omega],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 53 ∧ verseTotal .Greek v0_6 = 6722 := ⟨rfl, rfl⟩

/-- James 1:8 (Pym 44, 6120). -/
def v0_7 : VerseOf .Greek := [
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Iota, .Psi, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 44 ∧ verseTotal .Greek v0_7 = 6120 := ⟨rfl, rfl⟩

/-- James 1:9 (Pym 40, 7147). -/
def v0_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Omega],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Psi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 40 ∧ verseTotal .Greek v0_8 = 7147 := ⟨rfl, rfl⟩

/-- James 1:10 (Pym 58, 8521). -/
def v0_9 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 58 ∧ verseTotal .Greek v0_9 = 8521 := ⟨rfl, rfl⟩

/-- James 1:11 (Pym 157, 20032). -/
def v0_10 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Omega, .Nu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Upsilon, .Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Alpha, .Nu, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 157 ∧ verseTotal .Greek v0_10 = 20032 := ⟨rfl, rfl⟩

/-- James 1:12 (Pym 106, 10768). -/
def v0_11 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 106 ∧ verseTotal .Greek v0_11 = 10768 := ⟨rfl, rfl⟩

/-- James 1:13 (Pym 93, 7996). -/
def v0_12 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omega, .Nu],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 93 ∧ verseTotal .Greek v0_12 = 7996 := ⟨rfl, rfl⟩

/-- James 1:14 (Pym 65, 4435). -/
def v0_13 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Kappa, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Lambda, .Epsilon, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 65 ∧ verseTotal .Greek v0_13 = 4435 := ⟨rfl, rfl⟩

/-- James 1:15 (Pym 74, 5814). -/
def v0_14 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Iota, .Kappa, .Tau, .Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Upsilon, .Epsilon, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 74 ∧ verseTotal .Greek v0_14 = 5814 := ⟨rfl, rfl⟩

/-- James 1:16 (Pym 28, 2027). -/
def v0_15 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 28 ∧ verseTotal .Greek v0_15 = 2027 := ⟨rfl, rfl⟩

/-- James 1:17 (Pym 110, 12809). -/
def v0_16 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Delta, .Omicron, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Delta, .Omega, .Rho, .Eta, .Mu, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Omega, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Eta],
    [.Eta],
    [.Tau, .Rho, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Kappa, .Iota, .Alpha, .Sigma, .Mu, .Alpha]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 110 ∧ verseTotal .Greek v0_16 = 12809 := ⟨rfl, rfl⟩

/-- James 1:18 (Pym 76, 9072). -/
def v0_17 : VerseOf .Greek := [
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Upsilon, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Rho, .Chi, .Eta, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Tau, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 76 ∧ verseTotal .Greek v0_17 = 9072 := ⟨rfl, rfl⟩

/-- James 1:19 (Pym 88, 10536). -/
def v0_18 : VerseOf .Greek := [
    [.Iota, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Chi, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Gamma, .Eta, .Nu]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 88 ∧ verseTotal .Greek v0_18 = 10536 := ⟨rfl, rfl⟩

/-- James 1:20 (Pym 40, 2939). -/
def v0_19 : VerseOf .Greek := [
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Delta, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 40 ∧ verseTotal .Greek v0_19 = 2939 := ⟨rfl, rfl⟩

/-- James 1:21 (Pym 106, 11981). -/
def v0_20 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Rho, .Upsilon, .Pi, .Alpha, .Rho, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Iota],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Mu, .Phi, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 106 ∧ verseTotal .Greek v0_20 = 11981 := ⟨rfl, rfl⟩

/-- James 1:22 (Pym 61, 4128). -/
def v0_21 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Rho, .Omicron, .Alpha, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 61 ∧ verseTotal .Greek v0_21 = 4128 := ⟨rfl, rfl⟩

/-- James 1:23 (Pym 100, 12934). -/
def v0_22 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omicron, .Iota, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Pi, .Tau, .Rho, .Omega]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 100 ∧ verseTotal .Greek v0_22 = 12934 := ⟨rfl, rfl⟩

/-- James 1:24 (Pym 58, 4801). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omicron, .Eta, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Theta, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Pi, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 58 ∧ verseTotal .Greek v0_23 = 4801 := ⟨rfl, rfl⟩

/-- James 1:25 (Pym 137, 12374). -/
def v0_24 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Rho, .Omicron, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Lambda, .Eta, .Sigma, .Mu, .Omicron, .Nu, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 137 ∧ verseTotal .Greek v0_24 = 12374 := ⟨rfl, rfl⟩

/-- James 1:26 (Pym 91, 11342). -/
def v0_25 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Theta, .Rho, .Eta, .Sigma, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Chi, .Alpha, .Lambda, .Iota, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omega, .Nu],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Eta],
    [.Theta, .Rho, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 91 ∧ verseTotal .Greek v0_25 = 11342 := ⟨rfl, rfl⟩

/-- James 1:27 (Pym 126, 14475). -/
def v0_26 : VerseOf .Greek := [
    [.Theta, .Rho, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Iota, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Kappa, .Epsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Rho, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Eta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Sigma, .Pi, .Iota, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 126 ∧ verseTotal .Greek v0_26 = 14475 := ⟨rfl, rfl⟩

/-- James 2:1 (Pym 76, 11441). -/
def v0_27 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Psi, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 76 ∧ verseTotal .Greek v0_27 = 11441 := ⟨rfl, rfl⟩

/-- James 2:2 (Pym 93, 10476). -/
def v0_28 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Iota],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Upsilon, .Pi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Iota]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 93 ∧ verseTotal .Greek v0_28 = 10476 := ⟨rfl, rfl⟩

/-- James 2:3 (Pym 119, 16158). -/
def v0_29 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Beta, .Lambda, .Epsilon, .Psi, .Eta, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Sigma, .Theta, .Eta, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Tau, .Omega, .Chi, .Omega],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Sigma, .Upsilon],
    [.Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron, .Pi, .Omicron, .Delta, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 119 ∧ verseTotal .Greek v0_29 = 16158 := ⟨rfl, rfl⟩

/-- James 2:4 (Pym 56, 5112). -/
def v0_30 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 56 ∧ verseTotal .Greek v0_30 = 5112 := ⟨rfl, rfl⟩

/-- James 2:5 (Pym 134, 17655). -/
def v0_31 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 134 ∧ verseTotal .Greek v0_31 = 17655 := ⟨rfl, rfl⟩

/-- James 2:6 (Pym 90, 12573). -/
def v0_32 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Tau, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Rho, .Iota, .Alpha]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 90 ∧ verseTotal .Greek v0_32 = 12573 := ⟨rfl, rfl⟩

/-- James 2:7 (Pym 49, 5287). -/
def v0_33 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 49 ∧ verseTotal .Greek v0_33 = 5287 := ⟨rfl, rfl⟩

/-- James 2:8 (Pym 85, 8763). -/
def v0_34 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Iota, .Kappa, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 85 ∧ verseTotal .Greek v0_34 = 8763 := ⟨rfl, rfl⟩

/-- James 2:9 (Pym 70, 7374). -/
def v0_35 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Pi, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 70 ∧ verseTotal .Greek v0_35 = 7374 := ⟨rfl, rfl⟩

/-- James 2:10 (Pym 58, 5618). -/
def v0_36 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta],
    [.Pi, .Tau, .Alpha, .Iota, .Sigma, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Omicron, .Chi, .Omicron, .SigmaFinal]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 58 ∧ verseTotal .Greek v0_36 = 5618 := ⟨rfl, rfl⟩

/-- James 2:11 (Pym 84, 9100). -/
def v0_37 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 84 ∧ verseTotal .Greek v0_37 = 9100 := ⟨rfl, rfl⟩

/-- James 2:12 (Pym 65, 7977). -/
def v0_38 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 65 ∧ verseTotal .Greek v0_38 = 7977 := ⟨rfl, rfl⟩

/-- James 2:13 (Pym 59, 6500). -/
def v0_39 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 59 ∧ verseTotal .Greek v0_39 = 6500 := ⟨rfl, rfl⟩

/-- James 2:14 (Pym 76, 8680). -/
def v0_40 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Eta],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 76 ∧ verseTotal .Greek v0_40 = 8680 := ⟨rfl, rfl⟩

/-- James 2:15 (Pym 62, 7451). -/
def v0_41 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Iota, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Phi, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 62 ∧ verseTotal .Greek v0_41 = 7451 := ⟨rfl, rfl⟩

/-- James 2:16 (Pym 103, 12187). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Delta, .Omega, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota, .Tau, .Eta, .Delta, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 103 ∧ verseTotal .Greek v0_42 = 12187 := ⟨rfl, rfl⟩

/-- James 2:17 (Pym 46, 4970). -/
def v0_43 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Eta],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Nu, .Epsilon, .Kappa, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 46 ∧ verseTotal .Greek v0_43 = 4970 := ⟨rfl, rfl⟩

/-- James 2:18 (Pym 102, 16548). -/
def v0_44 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Epsilon, .Iota, .Xi, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 102 ∧ verseTotal .Greek v0_44 = 16548 := ⟨rfl, rfl⟩

/-- James 2:19 (Pym 75, 8764). -/
def v0_45 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 75 ∧ verseTotal .Greek v0_45 = 8764 := ⟨rfl, rfl⟩

/-- James 2:20 (Pym 58, 8790). -/
def v0_46 : VerseOf .Greek := [
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Epsilon],
    [.Kappa, .Epsilon, .Nu, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Alpha, .Rho, .Gamma, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 58 ∧ verseTotal .Greek v0_46 = 8790 := ⟨rfl, rfl⟩

/-- James 2:21 (Pym 78, 8493). -/
def v0_47 : VerseOf .Greek := [
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Alpha, .Nu, .Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .SigmaFinal],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 78 ∧ verseTotal .Greek v0_47 = 8493 := ⟨rfl, rfl⟩

/-- James 2:22 (Pym 69, 8579). -/
def v0_48 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Rho, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Theta, .Eta]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 69 ∧ verseTotal .Greek v0_48 = 8579 := ⟨rfl, rfl⟩

/-- James 2:23 (Pym 95, 10041). -/
def v0_49 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 95 ∧ verseTotal .Greek v0_49 = 10041 := ⟨rfl, rfl⟩

/-- James 2:24 (Pym 53, 6436). -/
def v0_50 : VerseOf .Greek := [
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Kappa],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 53 ∧ verseTotal .Greek v0_50 = 6436 := ⟨rfl, rfl⟩

/-- James 2:25 (Pym 83, 8480). -/
def v0_51 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Alpha, .Alpha, .Beta],
    [.Eta],
    [.Pi, .Omicron, .Rho, .Nu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Theta, .Eta],
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 83 ∧ verseTotal .Greek v0_51 = 8480 := ⟨rfl, rfl⟩

/-- James 2:26 (Pym 74, 12434). -/
def v0_52 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 74 ∧ verseTotal .Greek v0_52 = 12434 := ⟨rfl, rfl⟩

/-- James 3:1 (Pym 65, 4330). -/
def v0_53 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Lambda, .Eta, .Mu, .Psi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 65 ∧ verseTotal .Greek v0_53 = 4330 := ⟨rfl, rfl⟩

/-- James 3:2 (Pym 91, 10090). -/
def v0_54 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Tau, .Alpha, .Iota, .Omicron, .Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Pi, .Tau, .Alpha, .Iota, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Iota, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 91 ∧ verseTotal .Greek v0_54 = 10090 := ⟨rfl, rfl⟩

/-- James 3:3 (Pym 95, 12301). -/
def v0_55 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Iota, .Pi, .Pi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Alpha, .Lambda, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 95 ∧ verseTotal .Greek v0_55 = 12301 := ⟨rfl, rfl⟩

/-- James 3:4 (Pym 115, 13307). -/
def v0_56 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha],
    [.Tau, .Eta, .Lambda, .Iota, .Kappa, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Upsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Eta, .Delta, .Alpha, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta],
    [.Omicron, .Rho, .Mu, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Nu, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 115 ∧ verseTotal .Greek v0_56 = 13307 := ⟨rfl, rfl⟩

/-- James 3:5 (Pym 75, 7683). -/
def v0_57 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Chi, .Epsilon, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Kappa, .Omicron, .Nu],
    [.Pi, .Upsilon, .Rho],
    [.Eta, .Lambda, .Iota, .Kappa, .Eta, .Nu],
    [.Upsilon, .Lambda, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Pi, .Tau, .Epsilon, .Iota]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 75 ∧ verseTotal .Greek v0_57 = 7683 := ⟨rfl, rfl⟩

/-- James 3:6 (Pym 143, 16785). -/
def v0_58 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Pi, .Upsilon, .Rho],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta],
    [.Sigma, .Pi, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Chi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 143 ∧ verseTotal .Greek v0_58 = 16785 := ⟨rfl, rfl⟩

/-- James 3:7 (Pym 90, 10736). -/
def v0_59 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Phi, .Upsilon, .Sigma, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Rho, .Pi, .Epsilon, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha, .Lambda, .Iota, .Omega, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Alpha, .Mu, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Nu, .Eta]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 90 ∧ verseTotal .Greek v0_59 = 10736 := ⟨rfl, rfl⟩

/-- James 3:8 (Pym 75, 9200). -/
def v0_60 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Mu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Iota, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Eta, .Phi, .Omicron, .Rho, .Omicron, .Upsilon]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 75 ∧ verseTotal .Greek v0_60 = 9200 := ⟨rfl, rfl⟩

/-- James 3:9 (Pym 94, 11613). -/
def v0_61 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Omega, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Omicron, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 94 ∧ verseTotal .Greek v0_61 = 11613 := ⟨rfl, rfl⟩

/-- James 3:10 (Pym 76, 10574). -/
def v0_62 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 76 ∧ verseTotal .Greek v0_62 = 10574 := ⟨rfl, rfl⟩

/-- James 3:11 (Pym 46, 4736). -/
def v0_63 : VerseOf .Greek := [
    [.Mu, .Eta, .Tau, .Iota],
    [.Eta],
    [.Pi, .Eta, .Gamma, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Pi, .Eta, .SigmaFinal],
    [.Beta, .Rho, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Lambda, .Upsilon, .Kappa, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Iota, .Kappa, .Rho, .Omicron, .Nu]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 46 ∧ verseTotal .Greek v0_63 = 4736 := ⟨rfl, rfl⟩

/-- James 3:12 (Pym 74, 8135). -/
def v0_64 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Kappa, .Eta],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Gamma, .Lambda, .Upsilon, .Kappa, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 74 ∧ verseTotal .Greek v0_64 = 8135 := ⟨rfl, rfl⟩

/-- James 3:13 (Pym 80, 10847). -/
def v0_65 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Iota, .Xi, .Alpha, .Tau, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Iota],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 80 ∧ verseTotal .Greek v0_65 = 10847 := ⟨rfl, rfl⟩

/-- James 3:14 (Pym 85, 7503). -/
def v0_66 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Zeta, .Eta, .Lambda, .Omicron, .Nu],
    [.Pi, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 85 ∧ verseTotal .Greek v0_66 = 7503 := ⟨rfl, rfl⟩

/-- James 3:15 (Pym 64, 8047). -/
def v0_67 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Iota, .Kappa, .Eta],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omega, .Delta, .Eta, .SigmaFinal]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 64 ∧ verseTotal .Greek v0_67 = 8047 := ⟨rfl, rfl⟩

/-- James 3:16 (Pym 55, 3723). -/
def v0_68 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Zeta, .Eta, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Phi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 55 ∧ verseTotal .Greek v0_68 = 3723 := ⟨rfl, rfl⟩

/-- James 3:17 (Pym 109, 10728). -/
def v0_69 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Gamma, .Nu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Iota, .Kappa, .Eta],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Pi, .Epsilon, .Iota, .Theta, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Nu],
    [.Alpha, .Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 109 ∧ verseTotal .Greek v0_69 = 10728 := ⟨rfl, rfl⟩

/-- James 3:18 (Pym 55, 4101). -/
def v0_70 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 55 ∧ verseTotal .Greek v0_70 = 4101 := ⟨rfl, rfl⟩

/-- James 4:1 (Pym 90, 12468). -/
def v0_71 : VerseOf .Greek := [
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Eta, .Delta, .Omicron, .Nu, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 90 ∧ verseTotal .Greek v0_71 = 12468 := ⟨rfl, rfl⟩

/-- James 4:2 (Pym 107, 11577). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Lambda, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Tau, .Upsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Mu, .Alpha, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 107 ∧ verseTotal .Greek v0_72 = 11577 := ⟨rfl, rfl⟩

/-- James 4:3 (Pym 69, 6458). -/
def v0_73 : VerseOf .Greek := [
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Iota, .Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Delta, .Omicron, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Alpha, .Pi, .Alpha, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 69 ∧ verseTotal .Greek v0_73 = 6458 := ⟨rfl, rfl⟩

/-- James 4:4 (Pym 111, 13812). -/
def v0_74 : VerseOf .Greek := [
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Phi, .Iota, .Lambda, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Theta, .Eta],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 111 ∧ verseTotal .Greek v0_74 = 13812 := ⟨rfl, rfl⟩

/-- James 4:5 (Pym 69, 6603). -/
def v0_75 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Epsilon, .Nu, .Omega, .SigmaFinal],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Theta, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Pi, .Omicron, .Theta, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Omega, .Kappa, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 69 ∧ verseTotal .Greek v0_75 = 6603 := ⟨rfl, rfl⟩

/-- James 4:6 (Pym 80, 7898). -/
def v0_76 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Delta, .Iota, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Eta, .Phi, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Alpha, .Rho, .Iota, .Nu]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 80 ∧ verseTotal .Greek v0_76 = 7898 := ⟨rfl, rfl⟩

/-- James 4:7 (Pym 54, 9904). -/
def v0_77 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Upsilon, .Xi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 54 ∧ verseTotal .Greek v0_77 = 9904 := ⟨rfl, rfl⟩

/-- James 4:8 (Pym 76, 8654). -/
def v0_78 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Nu, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Psi, .Upsilon, .Chi, .Omicron, .Iota]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 76 ∧ verseTotal .Greek v0_78 = 8654 := ⟨rfl, rfl⟩

/-- James 4:9 (Pym 86, 10326). -/
def v0_79 : VerseOf .Greek := [
    [.Tau, .Alpha, .Lambda, .Alpha, .Iota, .Pi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Nu, .Theta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron],
    [.Gamma, .Epsilon, .Lambda, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Theta, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Tau, .Rho, .Alpha, .Pi, .Eta, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Phi, .Epsilon, .Iota, .Alpha, .Nu]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 86 ∧ verseTotal .Greek v0_79 = 10326 := ⟨rfl, rfl⟩

/-- James 4:10 (Pym 37, 6420). -/
def v0_80 : VerseOf .Greek := [
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 37 ∧ verseTotal .Greek v0_80 = 6420 := ⟨rfl, rfl⟩

/-- James 4:11 (Pym 137, 12666). -/
def v0_81 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 137 ∧ verseTotal .Greek v0_81 = 12666 := ⟨rfl, rfl⟩

/-- James 4:12 (Pym 78, 7832). -/
def v0_82 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Theta, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 78 ∧ verseTotal .Greek v0_82 = 7832 := ⟨rfl, rfl⟩

/-- James 4:13 (Pym 110, 7603). -/
def v0_83 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu, .Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 110 ∧ verseTotal .Greek v0_83 = 7603 := ⟨rfl, rfl⟩

/-- James 4:14 (Pym 94, 9492). -/
def v0_84 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Tau, .Mu, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Nu],
    [.Phi, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 94 ∧ verseTotal .Greek v0_84 = 9492 := ⟨rfl, rfl⟩

/-- James 4:15 (Pym 67, 5344). -/
def v0_85 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 67 ∧ verseTotal .Greek v0_85 = 5344 := ⟨rfl, rfl⟩

/-- James 4:16 (Pym 64, 7670). -/
def v0_86 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Alpha, .Upsilon, .Tau, .Eta],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 64 ∧ verseTotal .Greek v0_86 = 7670 := ⟨rfl, rfl⟩

/-- James 4:17 (Pym 49, 4903). -/
def v0_87 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 49 ∧ verseTotal .Greek v0_87 = 4903 := ⟨rfl, rfl⟩

/-- James 5:1 (Pym 74, 8764). -/
def v0_88 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Lambda, .Omicron, .Lambda, .Upsilon, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Lambda, .Alpha, .Iota, .Pi, .Omega, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 74 ∧ verseTotal .Greek v0_88 = 8764 := ⟨rfl, rfl⟩

/-- James 5:2 (Pym 50, 7009). -/
def v0_89 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Epsilon, .Sigma, .Eta, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Eta, .Tau, .Omicron, .Beta, .Rho, .Omega, .Tau, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 50 ∧ verseTotal .Greek v0_89 = 7009 := ⟨rfl, rfl⟩

/-- James 5:3 (Pym 120, 17300). -/
def v0_90 : VerseOf .Greek := [
    [.Omicron],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Gamma, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Pi, .Upsilon, .Rho],
    [.Epsilon, .Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 120 ∧ verseTotal .Greek v0_90 = 17300 := ⟨rfl, rfl⟩

/-- James 5:4 (Pym 126, 20855). -/
def v0_91 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Alpha, .Phi, .Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Beta, .Omicron, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Alpha, .Omega, .Theta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 126 ∧ verseTotal .Greek v0_91 = 20855 := ⟨rfl, rfl⟩

/-- James 5:5 (Pym 69, 8168). -/
def v0_92 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Rho, .Upsilon, .Phi, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Alpha, .Tau, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Theta, .Rho, .Epsilon, .Psi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Phi, .Alpha, .Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 69 ∧ verseTotal .Greek v0_92 = 8168 := ⟨rfl, rfl⟩

/-- James 5:6 (Pym 51, 5356). -/
def v0_93 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Epsilon, .Delta, .Iota, .Kappa, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Tau, .Iota, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 51 ∧ verseTotal .Greek v0_93 = 5356 := ⟨rfl, rfl⟩

/-- James 5:7 (Pym 128, 16857). -/
def v0_94 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Iota, .Mu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Eta],
    [.Pi, .Rho, .Omicron, .Iota, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Iota, .Mu, .Omicron, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 128 ∧ verseTotal .Greek v0_94 = 16857 := ⟨rfl, rfl⟩

/-- James 5:8 (Pym 72, 8110). -/
def v0_95 : VerseOf .Greek := [
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Rho, .Iota, .Xi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 72 ∧ verseTotal .Greek v0_95 = 8110 := ⟨rfl, rfl⟩

/-- James 5:9 (Pym 69, 7911). -/
def v0_96 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Sigma, .Tau, .Epsilon, .Nu, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Rho, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 69 ∧ verseTotal .Greek v0_96 = 7911 := ⟨rfl, rfl⟩

/-- James 5:10 (Pym 91, 9256). -/
def v0_97 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 91 ∧ verseTotal .Greek v0_97 = 9256 := ⟨rfl, rfl⟩

/-- James 5:11 (Pym 115, 13342). -/
def v0_98 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Omicron, .Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Iota, .Omega, .Beta],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Tau, .Iota, .Rho, .Mu, .Omega, .Nu]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 115 ∧ verseTotal .Greek v0_98 = 13342 := ⟨rfl, rfl⟩

/-- James 5:12 (Pym 118, 12966). -/
def v0_99 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Omicron, .Mu, .Nu, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Omicron, .Rho, .Kappa, .Omicron, .Nu],
    [.Eta, .Tau, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Nu, .Alpha, .Iota],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Upsilon, .Pi, .Omicron],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 118 ∧ verseTotal .Greek v0_99 = 12966 := ⟨rfl, rfl⟩

/-- James 5:13 (Pym 46, 6995). -/
def v0_100 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Omicron, .Pi, .Alpha, .Theta, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Omega],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Psi, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Omega]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 46 ∧ verseTotal .Greek v0_100 = 6995 := ⟨rfl, rfl⟩

/-- James 5:14 (Pym 121, 16443). -/
def v0_101 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Sigma, .Theta, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 121 ∧ verseTotal .Greek v0_101 = 16443 := ⟨rfl, rfl⟩

/-- James 5:15 (Pym 90, 11717). -/
def v0_102 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Upsilon, .Chi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Mu, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 90 ∧ verseTotal .Greek v0_102 = 11717 := ⟨rfl, rfl⟩

/-- James 5:16 (Pym 100, 10385). -/
def v0_103 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Iota, .Alpha, .Theta, .Eta, .Tau, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Iota, .Sigma, .Chi, .Upsilon, .Epsilon, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 100 ∧ verseTotal .Greek v0_103 = 10385 := ⟨rfl, rfl⟩

/-- James 5:17 (Pym 107, 10070). -/
def v0_104 : VerseOf .Greek := [
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .Pi, .Alpha, .Theta, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Beta, .Rho, .Epsilon, .Xi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Beta, .Rho, .Epsilon, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 107 ∧ verseTotal .Greek v0_104 = 10070 := ⟨rfl, rfl⟩

/-- James 5:18 (Pym 70, 6693). -/
def v0_105 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Upsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Epsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Eta],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 70 ∧ verseTotal .Greek v0_105 = 6693 := ⟨rfl, rfl⟩

/-- James 5:19 (Pym 63, 6130). -/
def v0_106 : VerseOf .Greek := [
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 63 ∧ verseTotal .Greek v0_106 = 6130 := ⟨rfl, rfl⟩

/-- James 5:20 (Pym 97, 15636). -/
def v0_107 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Epsilon, .Iota],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 97 ∧ verseTotal .Greek v0_107 = 15636 := ⟨rfl, rfl⟩
