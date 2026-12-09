/-!
# The Tapestry — NT 10-Eph, part 1 of 1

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


/-- Ephesians 1:1 (Pym 92, 12735). -/
def v0_0 : VerseOf .Greek := [
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_0_pair : verseCount .Greek v0_0 = 92 ∧ verseTotal .Greek v0_0 = 12735 := ⟨rfl, rfl⟩

/-- Ephesians 1:2 (Pym 56, 7306). -/
def v0_1 : VerseOf .Greek := [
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
theorem v0_1_pair : verseCount .Greek v0_1 = 56 ∧ verseTotal .Greek v0_1 = 7306 := ⟨rfl, rfl⟩

/-- Ephesians 1:3 (Pym 109, 13705). -/
def v0_2 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_2_pair : verseCount .Greek v0_2 = 109 ∧ verseTotal .Greek v0_2 = 13705 := ⟨rfl, rfl⟩

/-- Ephesians 1:4 (Pym 89, 10349). -/
def v0_3 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Omicron],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_3_pair : verseCount .Greek v0_3 = 89 ∧ verseTotal .Greek v0_3 = 10349 := ⟨rfl, rfl⟩

/-- Ephesians 1:5 (Pym 80, 9313). -/
def v0_4 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Omicron, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_4_pair : verseCount .Greek v0_4 = 80 ∧ verseTotal .Greek v0_4 = 9313 := ⟨rfl, rfl⟩

/-- Ephesians 1:6 (Pym 59, 8461). -/
def v0_5 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Tau, .Omega, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Mu, .Epsilon, .Nu, .Omega]
  ]
theorem v0_5_pair : verseCount .Greek v0_5 = 59 ∧ verseTotal .Greek v0_5 = 8461 := ⟨rfl, rfl⟩

/-- Ephesians 1:7 (Pym 93, 16231). -/
def v0_6 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_6_pair : verseCount .Greek v0_6 = 93 ∧ verseTotal .Greek v0_6 = 16231 := ⟨rfl, rfl⟩

/-- Ephesians 1:8 (Pym 43, 4031). -/
def v0_7 : VerseOf .Greek := [
    [.Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v0_7_pair : verseCount .Greek v0_7 = 43 ∧ verseTotal .Greek v0_7 = 4031 := ⟨rfl, rfl⟩

/-- Ephesians 1:9 (Pym 76, 10288). -/
def v0_8 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_8_pair : verseCount .Greek v0_8 = 76 ∧ verseTotal .Greek v0_8 = 10288 := ⟨rfl, rfl⟩

/-- Ephesians 1:10 (Pym 106, 15453). -/
def v0_9 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Omega, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_9_pair : verseCount .Greek v0_9 = 106 ∧ verseTotal .Greek v0_9 = 15453 := ⟨rfl, rfl⟩

/-- Ephesians 1:11 (Pym 93, 10606). -/
def v0_10 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Omicron, .Rho, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_10_pair : verseCount .Greek v0_10 = 93 ∧ verseTotal .Greek v0_10 = 10606 := ⟨rfl, rfl⟩

/-- Ephesians 1:12 (Pym 60, 8008). -/
def v0_11 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Lambda, .Pi, .Iota, .Kappa, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_11_pair : verseCount .Greek v0_11 = 60 ∧ verseTotal .Greek v0_11 = 8008 := ⟨rfl, rfl⟩

/-- Ephesians 1:13 (Pym 126, 17291). -/
def v0_12 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Iota, .Omega]
  ]
theorem v0_12_pair : verseCount .Greek v0_12 = 126 ∧ verseTotal .Greek v0_12 = 17291 := ⟨rfl, rfl⟩

/-- Ephesians 1:14 (Pym 83, 10528). -/
def v0_13 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Rho, .Rho, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_13_pair : verseCount .Greek v0_13 = 83 ∧ verseTotal .Greek v0_13 = 10528 := ⟨rfl, rfl⟩

/-- Ephesians 1:15 (Pym 83, 11114). -/
def v0_14 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_14_pair : verseCount .Greek v0_14 = 83 ∧ verseTotal .Greek v0_14 = 11114 := ⟨rfl, rfl⟩

/-- Ephesians 1:16 (Pym 61, 10624). -/
def v0_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Nu, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v0_15_pair : verseCount .Greek v0_15 = 61 ∧ verseTotal .Greek v0_15 = 10624 := ⟨rfl, rfl⟩

/-- Ephesians 1:17 (Pym 96, 14456). -/
def v0_16 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_16_pair : verseCount .Greek v0_16 = 96 ∧ verseTotal .Greek v0_16 = 14456 := ⟨rfl, rfl⟩

/-- Ephesians 1:18 (Pym 135, 18532). -/
def v0_17 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Phi, .Omega, .Tau, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_17_pair : verseCount .Greek v0_17 = 135 ∧ verseTotal .Greek v0_17 = 18532 := ⟨rfl, rfl⟩

/-- Ephesians 1:19 (Pym 102, 13969). -/
def v0_18 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Mu, .Epsilon, .Gamma, .Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_18_pair : verseCount .Greek v0_18 = 102 ∧ verseTotal .Greek v0_18 = 13969 := ⟨rfl, rfl⟩

/-- Ephesians 1:20 (Pym 80, 9076). -/
def v0_19 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Epsilon, .Nu, .Eta, .Rho, .Gamma, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_19_pair : verseCount .Greek v0_19 = 80 ∧ verseTotal .Greek v0_19 = 9076 := ⟨rfl, rfl⟩

/-- Ephesians 1:21 (Pym 121, 15686). -/
def v0_20 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Omega, .Nu, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_20_pair : verseCount .Greek v0_20 = 121 ∧ verseTotal .Greek v0_20 = 15686 := ⟨rfl, rfl⟩

/-- Ephesians 1:22 (Pym 73, 8379). -/
def v0_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v0_21_pair : verseCount .Greek v0_21 = 73 ∧ verseTotal .Greek v0_21 = 8379 := ⟨rfl, rfl⟩

/-- Ephesians 1:23 (Pym 57, 8246). -/
def v0_22 : VerseOf .Greek := [
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v0_22_pair : verseCount .Greek v0_22 = 57 ∧ verseTotal .Greek v0_22 = 8246 := ⟨rfl, rfl⟩

/-- Ephesians 2:1 (Pym 55, 6876). -/
def v0_23 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_23_pair : verseCount .Greek v0_23 = 55 ∧ verseTotal .Greek v0_23 = 6876 := ⟨rfl, rfl⟩

/-- Ephesians 2:2 (Pym 134, 17587). -/
def v0_24 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_24_pair : verseCount .Greek v0_24 = 134 ∧ verseTotal .Greek v0_24 = 17587 := ⟨rfl, rfl⟩

/-- Ephesians 2:3 (Pym 142, 14810). -/
def v0_25 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Phi, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Rho, .Gamma, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota]
  ]
theorem v0_25_pair : verseCount .Greek v0_25 = 142 ∧ verseTotal .Greek v0_25 = 14810 := ⟨rfl, rfl⟩

/-- Ephesians 2:4 (Pym 61, 5000). -/
def v0_26 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_26_pair : verseCount .Greek v0_26 = 61 ∧ verseTotal .Greek v0_26 = 5000 := ⟨rfl, rfl⟩

/-- Ephesians 2:5 (Pym 77, 12165). -/
def v0_27 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Pi, .Tau, .Omega, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Zeta, .Omega, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_27_pair : verseCount .Greek v0_27 = 77 ∧ verseTotal .Greek v0_27 = 12165 := ⟨rfl, rfl⟩

/-- Ephesians 2:6 (Pym 57, 6227). -/
def v0_28 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_28_pair : verseCount .Greek v0_28 = 57 ∧ verseTotal .Greek v0_28 = 6227 := ⟨rfl, rfl⟩

/-- Ephesians 2:7 (Pym 106, 14741). -/
def v0_29 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Iota, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Epsilon, .Phi],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_29_pair : verseCount .Greek v0_29 = 106 ∧ verseTotal .Greek v0_29 = 14741 := ⟨rfl, rfl⟩

/-- Ephesians 2:8 (Pym 63, 10027). -/
def v0_30 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Epsilon, .Sigma, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu]
  ]
theorem v0_30_pair : verseCount .Greek v0_30 = 63 ∧ verseTotal .Greek v0_30 = 10027 := ⟨rfl, rfl⟩

/-- Ephesians 2:9 (Pym 28, 3680). -/
def v0_31 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi],
    [.Epsilon, .Rho, .Gamma, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Upsilon, .Chi, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v0_31_pair : verseCount .Greek v0_31 = 28 ∧ verseTotal .Greek v0_31 = 3680 := ⟨rfl, rfl⟩

/-- Ephesians 2:10 (Pym 102, 10757). -/
def v0_32 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Mu, .Alpha],
    [.Kappa, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu]
  ]
theorem v0_32_pair : verseCount .Greek v0_32 = 102 ∧ verseTotal .Greek v0_32 = 10757 := ⟨rfl, rfl⟩

/-- Ephesians 2:11 (Pym 103, 9164). -/
def v0_33 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Kappa, .Rho, .Omicron, .Beta, .Upsilon, .Sigma, .Tau, .Iota, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Omicron, .Mu, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .Pi, .Omicron, .Iota, .Eta, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_33_pair : verseCount .Greek v0_33 = 103 ∧ verseTotal .Greek v0_33 = 9164 := ⟨rfl, rfl⟩

/-- Ephesians 2:12 (Pym 131, 17884). -/
def v0_34 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Kappa, .Alpha, .Iota],
    [.Xi, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Theta, .Eta, .Kappa, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Theta, .Epsilon, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v0_34_pair : verseCount .Greek v0_34 = 131 ∧ verseTotal .Greek v0_34 = 17884 := ⟨rfl, rfl⟩

/-- Ephesians 2:13 (Pym 75, 10270). -/
def v0_35 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Iota, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_35_pair : verseCount .Greek v0_35 = 75 ∧ verseTotal .Greek v0_35 = 10270 := ⟨rfl, rfl⟩

/-- Ephesians 2:14 (Pym 97, 12258). -/
def v0_36 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Tau, .Omicron, .Iota, .Chi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Rho, .Alpha, .Gamma, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Alpha, .Rho, .Kappa, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_36_pair : verseCount .Greek v0_36 = 97 ∧ verseTotal .Greek v0_36 = 12258 := ⟨rfl, rfl⟩

/-- Ephesians 2:15 (Pym 91, 10894). -/
def v0_37 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Delta, .Omicron, .Gamma, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Gamma, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Kappa, .Tau, .Iota, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu]
  ]
theorem v0_37_pair : verseCount .Greek v0_37 = 91 ∧ verseTotal .Greek v0_37 = 10894 := ⟨rfl, rfl⟩

/-- Ephesians 2:16 (Pym 83, 12346). -/
def v0_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Xi, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Theta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_38_pair : verseCount .Greek v0_38 = 83 ∧ verseTotal .Greek v0_38 = 12346 := ⟨rfl, rfl⟩

/-- Ephesians 2:17 (Pym 60, 4936). -/
def v0_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal]
  ]
theorem v0_39_pair : verseCount .Greek v0_39 = 60 ∧ verseTotal .Greek v0_39 = 4936 := ⟨rfl, rfl⟩

/-- Ephesians 2:18 (Pym 66, 7547). -/
def v0_40 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Nu, .Iota],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_40_pair : verseCount .Greek v0_40 = 66 ∧ verseTotal .Greek v0_40 = 7547 := ⟨rfl, rfl⟩

/-- Ephesians 2:19 (Pym 75, 7731). -/
def v0_41 : VerseOf .Greek := [
    [.Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Xi, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Kappa, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Mu, .Pi, .Omicron, .Lambda, .Iota, .Tau, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Kappa, .Epsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_41_pair : verseCount .Greek v0_41 = 75 ∧ verseTotal .Greek v0_41 = 7731 := ⟨rfl, rfl⟩

/-- Ephesians 2:20 (Pym 85, 13494). -/
def v0_42 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Rho, .Omicron, .Gamma, .Omega, .Nu, .Iota, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_42_pair : verseCount .Greek v0_42 = 85 ∧ verseTotal .Greek v0_42 = 13494 := ⟨rfl, rfl⟩

/-- Ephesians 2:21 (Pym 55, 5347). -/
def v0_43 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Rho, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta],
    [.Alpha, .Upsilon, .Xi, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Omicron, .Nu],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_43_pair : verseCount .Greek v0_43 = 55 ∧ verseTotal .Greek v0_43 = 5347 := ⟨rfl, rfl⟩

/-- Ephesians 2:22 (Pym 59, 6081). -/
def v0_44 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_44_pair : verseCount .Greek v0_44 = 59 ∧ verseTotal .Greek v0_44 = 6081 := ⟨rfl, rfl⟩

/-- Ephesians 3:1 (Pym 59, 11566). -/
def v0_45 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu]
  ]
theorem v0_45_pair : verseCount .Greek v0_45 = 59 ∧ verseTotal .Greek v0_45 = 11566 := ⟨rfl, rfl⟩

/-- Ephesians 3:2 (Pym 63, 6809). -/
def v0_46 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Epsilon],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v0_46_pair : verseCount .Greek v0_46 = 63 ∧ verseTotal .Greek v0_46 = 6809 := ⟨rfl, rfl⟩

/-- Ephesians 3:3 (Pym 58, 7595). -/
def v0_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Iota, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega]
  ]
theorem v0_47_pair : verseCount .Greek v0_47 = 58 ∧ verseTotal .Greek v0_47 = 7595 := ⟨rfl, rfl⟩

/-- Ephesians 3:4 (Pym 67, 10534). -/
def v0_48 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Nu, .Omicron, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_48_pair : verseCount .Greek v0_48 = 67 ∧ verseTotal .Greek v0_48 = 10534 := ⟨rfl, rfl⟩

/-- Ephesians 3:5 (Pym 109, 14821). -/
def v0_49 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_49_pair : verseCount .Greek v0_49 = 109 ∧ verseTotal .Greek v0_49 = 14821 := ⟨rfl, rfl⟩

/-- Ephesians 3:6 (Pym 87, 10311). -/
def v0_50 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Sigma, .Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Mu, .Epsilon, .Tau, .Omicron, .Chi, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_50_pair : verseCount .Greek v0_50 = 87 ∧ verseTotal .Greek v0_50 = 10311 := ⟨rfl, rfl⟩

/-- Ephesians 3:7 (Pym 94, 10938). -/
def v0_51 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_51_pair : verseCount .Greek v0_51 = 94 ∧ verseTotal .Greek v0_51 = 10938 := ⟨rfl, rfl⟩

/-- Ephesians 3:8 (Pym 101, 14679). -/
def v0_52 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Chi, .Iota, .Sigma, .Tau, .Omicron, .Tau, .Epsilon, .Rho, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Epsilon, .Xi, .Iota, .Chi, .Nu, .Iota, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_52_pair : verseCount .Greek v0_52 = 101 ∧ verseTotal .Greek v0_52 = 14679 := ⟨rfl, rfl⟩

/-- Ephesians 3:9 (Pym 94, 15417). -/
def v0_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Tau, .Iota, .Sigma, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta],
    [.Omicron, .Iota, .Kappa, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Tau, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Tau, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Iota]
  ]
theorem v0_53_pair : verseCount .Greek v0_53 = 94 ∧ verseTotal .Greek v0_53 = 15417 := ⟨rfl, rfl⟩

/-- Ephesians 3:10 (Pym 97, 10423). -/
def v0_54 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Theta, .Eta],
    [.Nu, .Upsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Pi, .Omicron, .Iota, .Kappa, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_54_pair : verseCount .Greek v0_54 = 97 ∧ verseTotal .Greek v0_54 = 10423 := ⟨rfl, rfl⟩

/-- Ephesians 3:11 (Pym 57, 11374). -/
def v0_55 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v0_55_pair : verseCount .Greek v0_55 = 57 ∧ verseTotal .Greek v0_55 = 11374 := ⟨rfl, rfl⟩

/-- Ephesians 3:12 (Pym 64, 7700). -/
def v0_56 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Omega, .Gamma, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Theta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_56_pair : verseCount .Greek v0_56 = 64 ∧ verseTotal .Greek v0_56 = 7700 := ⟨rfl, rfl⟩

/-- Ephesians 3:13 (Pym 63, 7551). -/
def v0_57 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_57_pair : verseCount .Greek v0_57 = 63 ∧ verseTotal .Greek v0_57 = 7551 := ⟨rfl, rfl⟩

/-- Ephesians 3:14 (Pym 41, 6135). -/
def v0_58 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Mu, .Pi, .Tau, .Omega],
    [.Tau, .Alpha],
    [.Gamma, .Omicron, .Nu, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v0_58_pair : verseCount .Greek v0_58 = 41 ∧ verseTotal .Greek v0_58 = 6135 := ⟨rfl, rfl⟩

/-- Ephesians 3:15 (Pym 43, 3156). -/
def v0_59 : VerseOf .Greek := [
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Gamma, .Eta, .SigmaFinal],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_59_pair : verseCount .Greek v0_59 = 43 ∧ verseTotal .Greek v0_59 = 3156 := ⟨rfl, rfl⟩

/-- Ephesians 3:16 (Pym 91, 12950). -/
def v0_60 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Alpha, .Iota, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v0_60_pair : verseCount .Greek v0_60 = 91 ∧ verseTotal .Greek v0_60 = 12950 := ⟨rfl, rfl⟩

/-- Ephesians 3:17 (Pym 86, 9465). -/
def v0_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Epsilon, .Rho, .Rho, .Iota, .Zeta, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Mu, .Epsilon, .Lambda, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v0_61_pair : verseCount .Greek v0_61 = 86 ∧ verseTotal .Greek v0_61 = 9465 := ⟨rfl, rfl⟩

/-- Ephesians 3:18 (Pym 76, 7738). -/
def v0_62 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Xi, .Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Psi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Theta, .Omicron, .SigmaFinal]
  ]
theorem v0_62_pair : verseCount .Greek v0_62 = 76 ∧ verseTotal .Greek v0_62 = 7738 := ⟨rfl, rfl⟩

/-- Ephesians 3:19 (Pym 84, 12535). -/
def v0_63 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_63_pair : verseCount .Greek v0_63 = 84 ∧ verseTotal .Greek v0_63 = 12535 := ⟨rfl, rfl⟩

/-- Ephesians 3:20 (Pym 96, 10451). -/
def v0_64 : VerseOf .Greek := [
    [.Tau, .Omega],
    [.Delta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Epsilon, .Kappa, .Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Upsilon],
    [.Omega, .Nu],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Eta],
    [.Nu, .Omicron, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v0_64_pair : verseCount .Greek v0_64 = 96 ∧ verseTotal .Greek v0_64 = 10451 := ⟨rfl, rfl⟩

/-- Ephesians 3:21 (Pym 76, 11408). -/
def v0_65 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu]
  ]
theorem v0_65_pair : verseCount .Greek v0_65 = 76 ∧ verseTotal .Greek v0_65 = 11408 := ⟨rfl, rfl⟩

/-- Ephesians 4:1 (Pym 69, 9216). -/
def v0_66 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Alpha, .Xi, .Iota, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v0_66_pair : verseCount .Greek v0_66 = 69 ∧ verseTotal .Greek v0_66 = 9216 := ⟨rfl, rfl⟩

/-- Ephesians 4:2 (Pym 75, 7604). -/
def v0_67 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omicron, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Alpha, .Upsilon, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_67_pair : verseCount .Greek v0_67 = 75 ∧ verseTotal .Greek v0_67 = 7604 := ⟨rfl, rfl⟩

/-- Ephesians 4:3 (Pym 62, 8611). -/
def v0_68 : VerseOf .Greek := [
    [.Sigma, .Pi, .Omicron, .Upsilon, .Delta, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Delta, .Epsilon, .Sigma, .Mu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_68_pair : verseCount .Greek v0_68 = 62 ∧ verseTotal .Greek v0_68 = 8611 := ⟨rfl, rfl⟩

/-- Ephesians 4:4 (Pym 58, 6510). -/
def v0_69 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Mu, .Iota, .Alpha],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_69_pair : verseCount .Greek v0_69 = 58 ∧ verseTotal .Greek v0_69 = 6510 := ⟨rfl, rfl⟩

/-- Ephesians 4:5 (Pym 28, 2555). -/
def v0_70 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha]
  ]
theorem v0_70_pair : verseCount .Greek v0_70 = 28 ∧ verseTotal .Greek v0_70 = 2555 := ⟨rfl, rfl⟩

/-- Ephesians 4:6 (Pym 53, 5500). -/
def v0_71 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu]
  ]
theorem v0_71_pair : verseCount .Greek v0_71 = 53 ∧ verseTotal .Greek v0_71 = 5500 := ⟨rfl, rfl⟩

/-- Ephesians 4:7 (Pym 57, 8638). -/
def v0_72 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_72_pair : verseCount .Greek v0_72 = 57 ∧ verseTotal .Greek v0_72 = 8638 := ⟨rfl, rfl⟩

/-- Ephesians 4:8 (Pym 69, 9359). -/
def v0_73 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Omicron, .SigmaFinal],
    [.Eta, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Iota, .Chi, .Mu, .Alpha, .Lambda, .Omega, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Delta, .Omicron, .Mu, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_73_pair : verseCount .Greek v0_73 = 69 ∧ verseTotal .Greek v0_73 = 9359 := ⟨rfl, rfl⟩

/-- Ephesians 4:9 (Pym 55, 5045). -/
def v0_74 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Omega, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_74_pair : verseCount .Greek v0_74 = 55 ∧ verseTotal .Greek v0_74 = 5045 := ⟨rfl, rfl⟩

/-- Ephesians 4:10 (Pym 68, 9845). -/
def v0_75 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Sigma, .Eta],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v0_75_pair : verseCount .Greek v0_75 = 68 ∧ verseTotal .Greek v0_75 = 9845 := ⟨rfl, rfl⟩

/-- Ephesians 4:11 (Pym 91, 11153). -/
def v0_76 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v0_76_pair : verseCount .Greek v0_76 = 91 ∧ verseTotal .Greek v0_76 = 11153 := ⟨rfl, rfl⟩

/-- Ephesians 4:12 (Pym 75, 10173). -/
def v0_77 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Rho, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_77_pair : verseCount .Greek v0_77 = 75 ∧ verseTotal .Greek v0_77 = 10173 := ⟨rfl, rfl⟩

/-- Ephesians 4:13 (Pym 132, 19001). -/
def v0_78 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_78_pair : verseCount .Greek v0_78 = 132 ∧ verseTotal .Greek v0_78 = 19001 := ⟨rfl, rfl⟩

/-- Ephesians 4:14 (Pym 130, 13025). -/
def v0_79 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Omega, .Mu, .Epsilon, .Nu],
    [.Nu, .Eta, .Pi, .Iota, .Omicron, .Iota],
    [.Kappa, .Lambda, .Upsilon, .Delta, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Upsilon, .Beta, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Upsilon, .Rho, .Gamma, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Theta, .Omicron, .Delta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_79_pair : verseCount .Greek v0_79 = 130 ∧ verseTotal .Greek v0_79 = 13025 := ⟨rfl, rfl⟩

/-- Ephesians 4:15 (Pym 65, 7455). -/
def v0_80 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Alpha, .Upsilon, .Xi, .Eta, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_80_pair : verseCount .Greek v0_80 = 65 ∧ verseTotal .Greek v0_80 = 7455 := ⟨rfl, rfl⟩

/-- Ephesians 4:16 (Pym 162, 17333). -/
def v0_81 : VerseOf .Greek := [
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Rho, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Iota, .Beta, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Chi, .Omicron, .Rho, .Eta, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Rho, .Omega],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Xi, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v0_81_pair : verseCount .Greek v0_81 = 162 ∧ verseTotal .Greek v0_81 = 17333 := ⟨rfl, rfl⟩

/-- Ephesians 4:17 (Pym 99, 12472). -/
def v0_82 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Theta, .Nu, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Alpha, .Tau, .Alpha, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_82_pair : verseCount .Greek v0_82 = 99 ∧ verseTotal .Greek v0_82 = 12472 := ⟨rfl, rfl⟩

/-- Ephesians 4:18 (Pym 111, 14511). -/
def v0_83 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Kappa, .Omicron, .Tau, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Nu, .Omicron, .Iota, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omega, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_83_pair : verseCount .Greek v0_83 = 111 ∧ verseTotal .Greek v0_83 = 14511 := ⟨rfl, rfl⟩

/-- Ephesians 4:19 (Pym 81, 6353). -/
def v0_84 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Gamma, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Sigma, .Epsilon, .Lambda, .Gamma, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha]
  ]
theorem v0_84_pair : verseCount .Greek v0_84 = 81 ∧ verseTotal .Greek v0_84 = 6353 := ⟨rfl, rfl⟩

/-- Ephesians 4:20 (Pym 32, 5619). -/
def v0_85 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Theta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v0_85_pair : verseCount .Greek v0_85 = 32 ∧ verseTotal .Greek v0_85 = 5619 := ⟨rfl, rfl⟩

/-- Ephesians 4:21 (Pym 62, 7883). -/
def v0_86 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Gamma, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Chi, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v0_86_pair : verseCount .Greek v0_86 = 62 ∧ verseTotal .Greek v0_86 = 7883 := ⟨rfl, rfl⟩

/-- Ephesians 4:22 (Pym 95, 9519). -/
def v0_87 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Theta, .Epsilon, .Iota, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Upsilon, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_87_pair : verseCount .Greek v0_87 = 95 ∧ verseTotal .Greek v0_87 = 9519 := ⟨rfl, rfl⟩

/-- Ephesians 4:23 (Pym 34, 5242). -/
def v0_88 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Nu, .Epsilon, .Omicron, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_88_pair : verseCount .Greek v0_88 = 34 ∧ verseTotal .Greek v0_88 = 5242 := ⟨rfl, rfl⟩

/-- Ephesians 4:24 (Pym 84, 7062). -/
def v0_89 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Tau, .Iota, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Iota, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_89_pair : verseCount .Greek v0_89 = 84 ∧ verseTotal .Greek v0_89 = 7062 := ⟨rfl, rfl⟩

/-- Ephesians 4:25 (Pym 81, 7911). -/
def v0_90 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Eta]
  ]
theorem v0_90_pair : verseCount .Greek v0_90 = 81 ∧ verseTotal .Greek v0_90 = 7911 := ⟨rfl, rfl⟩

/-- Ephesians 4:26 (Pym 57, 6120). -/
def v0_91 : VerseOf .Greek := [
    [.Omicron, .Rho, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Alpha, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota, .Delta, .Upsilon, .Epsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Rho, .Gamma, .Iota, .Sigma, .Mu, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_91_pair : verseCount .Greek v0_91 = 57 ∧ verseTotal .Greek v0_91 = 6120 := ⟨rfl, rfl⟩

/-- Ephesians 4:27 (Pym 24, 3037). -/
def v0_92 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Iota, .Delta, .Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omega]
  ]
theorem v0_92_pair : verseCount .Greek v0_92 = 24 ∧ verseTotal .Greek v0_92 = 3037 := ⟨rfl, rfl⟩

/-- Ephesians 4:28 (Pym 103, 11625). -/
def v0_93 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Omega, .Nu],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Epsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Pi, .Iota, .Alpha, .Tau, .Omega],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Chi, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Iota]
  ]
theorem v0_93_pair : verseCount .Greek v0_93 = 103 ∧ verseTotal .Greek v0_93 = 11625 := ⟨rfl, rfl⟩

/-- Ephesians 4:29 (Pym 104, 12827). -/
def v0_94 : VerseOf .Greek := [
    [.Pi, .Alpha, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Sigma, .Alpha, .Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omega],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v0_94_pair : verseCount .Greek v0_94 = 104 ∧ verseTotal .Greek v0_94 = 12827 := ⟨rfl, rfl⟩

/-- Ephesians 4:30 (Pym 70, 9214). -/
def v0_95 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Lambda, .Upsilon, .Pi, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Sigma, .Phi, .Rho, .Alpha, .Gamma, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Rho, .Omega, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v0_95_pair : verseCount .Greek v0_95 = 70 ∧ verseTotal .Greek v0_95 = 9214 := ⟨rfl, rfl⟩

/-- Ephesians 4:31 (Pym 70, 6851). -/
def v0_96 : VerseOf .Greek := [
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Pi, .Iota, .Kappa, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha],
    [.Alpha, .Rho, .Theta, .Eta, .Tau, .Omega],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Kappa, .Alpha, .Kappa, .Iota, .Alpha]
  ]
theorem v0_96_pair : verseCount .Greek v0_96 = 70 ∧ verseTotal .Greek v0_96 = 6851 := ⟨rfl, rfl⟩

/-- Ephesians 4:32 (Pym 88, 11219). -/
def v0_97 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Rho, .Eta, .Sigma, .Tau, .Omicron, .Iota],
    [.Epsilon, .Upsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Omicron, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Tau, .Omicron],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v0_97_pair : verseCount .Greek v0_97 = 88 ∧ verseTotal .Greek v0_97 = 11219 := ⟨rfl, rfl⟩

/-- Ephesians 5:1 (Pym 38, 4235). -/
def v0_98 : VerseOf .Greek := [
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Alpha]
  ]
theorem v0_98_pair : verseCount .Greek v0_98 = 38 ∧ verseTotal .Greek v0_98 = 4235 := ⟨rfl, rfl⟩

/-- Ephesians 5:2 (Pym 113, 13484). -/
def v0_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Eta, .Mu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Sigma, .Mu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Omega, .Delta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_99_pair : verseCount .Greek v0_99 = 113 ∧ verseTotal .Greek v0_99 = 13484 := ⟨rfl, rfl⟩

/-- Ephesians 5:3 (Pym 72, 4768). -/
def v0_100 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Xi, .Iota, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_100_pair : verseCount .Greek v0_100 = 72 ∧ verseTotal .Greek v0_100 = 4768 := ⟨rfl, rfl⟩

/-- Ephesians 5:4 (Pym 65, 6150). -/
def v0_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Rho, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Upsilon, .Tau, .Rho, .Alpha, .Pi, .Epsilon, .Lambda, .Iota, .Alpha],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha]
  ]
theorem v0_101_pair : verseCount .Greek v0_101 = 65 ∧ verseTotal .Greek v0_101 = 6150 := ⟨rfl, rfl⟩

/-- Ephesians 5:5 (Pym 121, 13523). -/
def v0_102 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Sigma, .Tau, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Epsilon, .Kappa, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .Lambda, .Omicron, .Lambda, .Alpha, .Tau, .Rho, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_102_pair : verseCount .Greek v0_102 = 121 ∧ verseTotal .Greek v0_102 = 13523 := ⟨rfl, rfl⟩

/-- Ephesians 5:6 (Pym 83, 9688). -/
def v0_103 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Tau, .Alpha, .Tau, .Omega],
    [.Kappa, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Rho, .Gamma, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v0_103_pair : verseCount .Greek v0_103 = 83 ∧ verseTotal .Greek v0_103 = 9688 := ⟨rfl, rfl⟩

/-- Ephesians 5:7 (Pym 27, 4136). -/
def v0_104 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Sigma, .Upsilon, .Mu, .Mu, .Epsilon, .Tau, .Omicron, .Chi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v0_104_pair : verseCount .Greek v0_104 = 27 ∧ verseTotal .Greek v0_104 = 4136 := ⟨rfl, rfl⟩

/-- Ephesians 5:8 (Pym 54, 9268). -/
def v0_105 : VerseOf .Greek := [
    [.Eta, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omega, .SigmaFinal],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v0_105_pair : verseCount .Greek v0_105 = 54 ∧ verseTotal .Greek v0_105 = 9268 := ⟨rfl, rfl⟩

/-- Ephesians 5:9 (Pym 56, 6000). -/
def v0_106 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omega, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v0_106_pair : verseCount .Greek v0_106 = 56 ∧ verseTotal .Greek v0_106 = 6000 := ⟨rfl, rfl⟩

/-- Ephesians 5:10 (Pym 35, 5213). -/
def v0_107 : VerseOf .Greek := [
    [.Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_107_pair : verseCount .Greek v0_107 = 35 ∧ verseTotal .Greek v0_107 = 5213 := ⟨rfl, rfl⟩

/-- Ephesians 5:11 (Pym 69, 7276). -/
def v0_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Omicron, .Iota, .Nu, .Omega, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v0_108_pair : verseCount .Greek v0_108 = 69 ∧ verseTotal .Greek v0_108 = 7276 := ⟨rfl, rfl⟩

/-- Ephesians 5:12 (Pym 46, 5423). -/
def v0_109 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Rho, .Upsilon, .Phi, .Eta],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Iota, .Sigma, .Chi, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v0_109_pair : verseCount .Greek v0_109 = 46 ∧ verseTotal .Greek v0_109 = 5423 := ⟨rfl, rfl⟩

/-- Ephesians 5:13 (Pym 40, 6178). -/
def v0_110 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Upsilon, .Tau, .Alpha, .Iota]
  ]
theorem v0_110_pair : verseCount .Greek v0_110 = 40 ∧ verseTotal .Greek v0_110 = 6178 := ⟨rfl, rfl⟩

/-- Ephesians 5:14 (Pym 94, 11491). -/
def v0_111 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon],
    [.Omicron],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_111_pair : verseCount .Greek v0_111 = 94 ∧ verseTotal .Greek v0_111 = 11491 := ⟨rfl, rfl⟩

/-- Ephesians 5:15 (Pym 51, 7866). -/
def v0_112 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Omega, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Omega, .SigmaFinal],
    [.Alpha, .Sigma, .Omicron, .Phi, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Phi, .Omicron, .Iota]
  ]
theorem v0_112_pair : verseCount .Greek v0_112 = 51 ∧ verseTotal .Greek v0_112 = 7866 := ⟨rfl, rfl⟩

/-- Ephesians 5:16 (Pym 46, 2312). -/
def v0_113 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v0_113_pair : verseCount .Greek v0_113 = 46 ∧ verseTotal .Greek v0_113 = 2312 := ⟨rfl, rfl⟩

/-- Ephesians 5:17 (Pym 54, 5986). -/
def v0_114 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Phi, .Rho, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_114_pair : verseCount .Greek v0_114 = 54 ∧ verseTotal .Greek v0_114 = 5986 := ⟨rfl, rfl⟩

/-- Ephesians 5:18 (Pym 56, 6539). -/
def v0_115 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Theta, .Upsilon, .Sigma, .Kappa, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Iota, .Nu, .Omega],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Sigma, .Omega, .Tau, .Iota, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_115_pair : verseCount .Greek v0_115 = 56 ∧ verseTotal .Greek v0_115 = 6539 := ⟨rfl, rfl⟩

/-- Ephesians 5:19 (Pym 90, 12298). -/
def v0_116 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Psi, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Delta, .Alpha, .Iota, .SigmaFinal],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Psi, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_116_pair : verseCount .Greek v0_116 = 90 ∧ verseTotal .Greek v0_116 = 12298 := ⟨rfl, rfl⟩

/-- Ephesians 5:20 (Pym 78, 13381). -/
def v0_117 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Rho, .Iota]
  ]
theorem v0_117_pair : verseCount .Greek v0_117 = 78 ∧ verseTotal .Greek v0_117 = 13381 := ⟨rfl, rfl⟩

/-- Ephesians 5:21 (Pym 34, 4982). -/
def v0_118 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Phi, .Omicron, .Beta, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_118_pair : verseCount .Greek v0_118 = 34 ∧ verseTotal .Greek v0_118 = 4982 := ⟨rfl, rfl⟩

/-- Ephesians 5:22 (Pym 37, 5430). -/
def v0_119 : VerseOf .Greek := [
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_119_pair : verseCount .Greek v0_119 = 37 ∧ verseTotal .Greek v0_119 = 5430 := ⟨rfl, rfl⟩

/-- Ephesians 5:23 (Pym 80, 11837). -/
def v0_120 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v0_120_pair : verseCount .Greek v0_120 = 80 ∧ verseTotal .Greek v0_120 = 11837 := ⟨rfl, rfl⟩

/-- Ephesians 5:24 (Pym 71, 10034). -/
def v0_121 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omega, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Upsilon, .Pi, .Omicron, .Tau, .Alpha, .Sigma, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota]
  ]
theorem v0_121_pair : verseCount .Greek v0_121 = 71 ∧ verseTotal .Greek v0_121 = 10034 := ⟨rfl, rfl⟩

/-- Ephesians 5:25 (Pym 89, 9101). -/
def v0_122 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v0_122_pair : verseCount .Greek v0_122 = 89 ∧ verseTotal .Greek v0_122 = 9101 := ⟨rfl, rfl⟩

/-- Ephesians 5:26 (Pym 48, 6644). -/
def v0_123 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Eta],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Lambda, .Omicron, .Upsilon, .Tau, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Delta, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v0_123_pair : verseCount .Greek v0_123 = 48 ∧ verseTotal .Greek v0_123 = 6644 := ⟨rfl, rfl⟩

/-- Ephesians 5:27 (Pym 97, 11879). -/
def v0_124 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu, .Delta, .Omicron, .Xi, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Sigma, .Pi, .Iota, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Rho, .Upsilon, .Tau, .Iota, .Delta, .Alpha],
    [.Eta],
    [.Tau, .Iota],
    [.Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Mu, .Omega, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v0_124_pair : verseCount .Greek v0_124 = 97 ∧ verseTotal .Greek v0_124 = 11879 := ⟨rfl, rfl⟩

/-- Ephesians 5:28 (Pym 99, 14599). -/
def v0_125 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha]
  ]
theorem v0_125_pair : verseCount .Greek v0_125 = 99 ∧ verseTotal .Greek v0_125 = 14599 := ⟨rfl, rfl⟩

/-- Ephesians 5:29 (Pym 89, 8867). -/
def v0_126 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Epsilon, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Alpha, .Lambda, .Pi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_126_pair : verseCount .Greek v0_126 = 89 ∧ verseTotal .Greek v0_126 = 8867 := ⟨rfl, rfl⟩

/-- Ephesians 5:30 (Pym 27, 4315). -/
def v0_127 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_127_pair : verseCount .Greek v0_127 = 27 ∧ verseTotal .Greek v0_127 = 4315 := ⟨rfl, rfl⟩

/-- Ephesians 5:31 (Pym 109, 11047). -/
def v0_128 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu]
  ]
theorem v0_128_pair : verseCount .Greek v0_128 = 109 ∧ verseTotal .Greek v0_128 = 11047 := ⟨rfl, rfl⟩

/-- Ephesians 5:32 (Pym 62, 7450). -/
def v0_129 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Epsilon, .Gamma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu]
  ]
theorem v0_129_pair : verseCount .Greek v0_129 = 62 ∧ verseTotal .Greek v0_129 = 7450 := ⟨rfl, rfl⟩

/-- Ephesians 5:33 (Pym 88, 10623). -/
def v0_130 : VerseOf .Greek := [
    [.Pi, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Omega],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Epsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Phi, .Omicron, .Beta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v0_130_pair : verseCount .Greek v0_130 = 88 ∧ verseTotal .Greek v0_130 = 10623 := ⟨rfl, rfl⟩

/-- Ephesians 6:1 (Pym 59, 7975). -/
def v0_131 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v0_131_pair : verseCount .Greek v0_131 = 59 ∧ verseTotal .Greek v0_131 = 7975 := ⟨rfl, rfl⟩

/-- Ephesians 6:2 (Pym 59, 5798). -/
def v0_132 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha]
  ]
theorem v0_132_pair : verseCount .Greek v0_132 = 59 ∧ verseTotal .Greek v0_132 = 5798 := ⟨rfl, rfl⟩

/-- Ephesians 6:3 (Pym 42, 3512). -/
def v0_133 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Upsilon],
    [.Sigma, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Eta],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Chi, .Rho, .Omicron, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal]
  ]
theorem v0_133_pair : verseCount .Greek v0_133 = 42 ∧ verseTotal .Greek v0_133 = 3512 := ⟨rfl, rfl⟩

/-- Ephesians 6:4 (Pym 79, 7444). -/
def v0_134 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Omicron, .Rho, .Gamma, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Kappa, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Upsilon, .Theta, .Epsilon, .Sigma, .Iota, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_134_pair : verseCount .Greek v0_134 = 79 ∧ verseTotal .Greek v0_134 = 7444 := ⟨rfl, rfl⟩

/-- Ephesians 6:5 (Pym 89, 13476). -/
def v0_135 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Upsilon, .Pi, .Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Pi, .Lambda, .Omicron, .Tau, .Eta, .Tau, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omega]
  ]
theorem v0_135_pair : verseCount .Greek v0_135 = 89 ∧ verseTotal .Greek v0_135 = 13476 := ⟨rfl, rfl⟩

/-- Ephesians 6:6 (Pym 83, 12260). -/
def v0_136 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Delta, .Omicron, .Upsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal]
  ]
theorem v0_136_pair : verseCount .Greek v0_136 = 83 ∧ verseTotal .Greek v0_136 = 12260 := ⟨rfl, rfl⟩

/-- Ephesians 6:7 (Pym 45, 7886). -/
def v0_137 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_137_pair : verseCount .Greek v0_137 = 45 ∧ verseTotal .Greek v0_137 = 7886 := ⟨rfl, rfl⟩

/-- Ephesians 6:8 (Pym 79, 7617). -/
def v0_138 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Eta],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Omicron, .Mu, .Iota, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v0_138_pair : verseCount .Greek v0_138 = 79 ∧ verseTotal .Greek v0_138 = 7617 := ⟨rfl, rfl⟩

/-- Ephesians 6:9 (Pym 130, 16413). -/
def v0_139 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Iota],
    [.Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Iota, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Lambda, .Eta, .Mu, .Psi, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v0_139_pair : verseCount .Greek v0_139 = 130 ∧ verseTotal .Greek v0_139 = 16413 := ⟨rfl, rfl⟩

/-- Ephesians 6:10 (Pym 55, 8830). -/
def v0_140 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Nu, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_140_pair : verseCount .Greek v0_140 = 55 ∧ verseTotal .Greek v0_140 = 8830 := ⟨rfl, rfl⟩

/-- Ephesians 6:11 (Pym 79, 8215). -/
def v0_141 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Pi, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Theta, .Omicron, .Delta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v0_141_pair : verseCount .Greek v0_141 = 79 ∧ verseTotal .Greek v0_141 = 8215 := ⟨rfl, rfl⟩

/-- Ephesians 6:12 (Pym 148, 16835). -/
def v0_142 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Eta],
    [.Pi, .Alpha, .Lambda, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Rho, .Kappa, .Alpha],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Kappa, .Rho, .Alpha, .Tau, .Omicron, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Kappa, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v0_142_pair : verseCount .Greek v0_142 = 148 ∧ verseTotal .Greek v0_142 = 16835 := ⟨rfl, rfl⟩

/-- Ephesians 6:13 (Pym 103, 8282). -/
def v0_143 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Nu, .Omicron, .Pi, .Lambda, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Tau, .Eta],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Rho, .Gamma, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v0_143_pair : verseCount .Greek v0_143 = 103 ∧ verseTotal .Greek v0_143 = 8282 := ⟨rfl, rfl⟩

/-- Ephesians 6:14 (Pym 79, 9396). -/
def v0_144 : VerseOf .Greek := [
    [.Sigma, .Tau, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Zeta, .Omega, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Sigma, .Phi, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Omega, .Rho, .Alpha, .Kappa, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_144_pair : verseCount .Greek v0_144 = 79 ∧ verseTotal .Greek v0_144 = 9396 := ⟨rfl, rfl⟩

/-- Ephesians 6:15 (Pym 58, 5572). -/
def v0_145 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal]
  ]
theorem v0_145_pair : verseCount .Greek v0_145 = 58 ∧ verseTotal .Greek v0_145 = 5572 := ⟨rfl, rfl⟩

/-- Ephesians 6:16 (Pym 86, 10304). -/
def v0_146 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Upsilon, .Rho, .Epsilon, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Beta, .Epsilon, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Upsilon, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Beta, .Epsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v0_146_pair : verseCount .Greek v0_146 = 86 ∧ verseTotal .Greek v0_146 = 10304 := ⟨rfl, rfl⟩

/-- Ephesians 6:17 (Pym 77, 8520). -/
def v0_147 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v0_147_pair : verseCount .Greek v0_147 = 77 ∧ verseTotal .Greek v0_147 = 8520 := ⟨rfl, rfl⟩

/-- Ephesians 6:18 (Pym 131, 15460). -/
def v0_148 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Gamma, .Rho, .Upsilon, .Pi, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Rho, .Tau, .Epsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu]
  ]
theorem v0_148_pair : verseCount .Greek v0_148 = 131 ∧ verseTotal .Greek v0_148 = 15460 := ⟨rfl, rfl⟩

/-- Ephesians 6:19 (Pym 91, 9472). -/
def v0_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Omicron, .Theta, .Eta],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Omicron, .Upsilon]
  ]
theorem v0_149_pair : verseCount .Greek v0_149 = 91 ∧ verseTotal .Greek v0_149 = 9472 := ⟨rfl, rfl⟩

/-- Ephesians 6:20 (Pym 58, 7860). -/
def v0_150 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Epsilon, .Upsilon, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Sigma, .Omega, .Mu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v0_150_pair : verseCount .Greek v0_150 = 58 ∧ verseTotal .Greek v0_150 = 7860 := ⟨rfl, rfl⟩

/-- Ephesians 6:21 (Pym 99, 11405). -/
def v0_151 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Upsilon, .Chi, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega]
  ]
theorem v0_151_pair : verseCount .Greek v0_151 = 99 ∧ verseTotal .Greek v0_151 = 11405 := ⟨rfl, rfl⟩

/-- Ephesians 6:22 (Pym 73, 9385). -/
def v0_152 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v0_152_pair : verseCount .Greek v0_152 = 73 ∧ verseTotal .Greek v0_152 = 9385 := ⟨rfl, rfl⟩

/-- Ephesians 6:23 (Pym 71, 8431). -/
def v0_153 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v0_153_pair : verseCount .Greek v0_153 = 71 ∧ verseTotal .Greek v0_153 = 8431 := ⟨rfl, rfl⟩

/-- Ephesians 6:24 (Pym 64, 10694). -/
def v0_154 : VerseOf .Greek := [
    [.Eta],
    [.Chi, .Alpha, .Rho, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Phi, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha]
  ]
theorem v0_154_pair : verseCount .Greek v0_154 = 64 ∧ verseTotal .Greek v0_154 = 10694 := ⟨rfl, rfl⟩
