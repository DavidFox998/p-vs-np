/-!
# The Tapestry — NT 01-Mt, part 2 of 3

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


/-- Matthew 13:6 (Pym 58, 4082). -/
def v1_0 : VerseOf .Greek := [
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Upsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 58 ∧ verseTotal .Greek v1_0 = 4082 := ⟨rfl, rfl⟩

/-- Matthew 13:7 (Pym 59, 2734). -/
def v1_1 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Nu, .Iota, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 59 ∧ verseTotal .Greek v1_1 = 2734 := ⟨rfl, rfl⟩

/-- Matthew 13:8 (Pym 77, 4377). -/
def v1_2 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 77 ∧ verseTotal .Greek v1_2 = 4377 := ⟨rfl, rfl⟩

/-- Matthew 13:9 (Pym 15, 4222). -/
def v1_3 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 15 ∧ verseTotal .Greek v1_3 = 4222 := ⟨rfl, rfl⟩

/-- Matthew 13:10 (Pym 62, 5378). -/
def v1_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 62 ∧ verseTotal .Greek v1_4 = 5378 := ⟨rfl, rfl⟩

/-- Matthew 13:11 (Pym 95, 10094). -/
def v1_5 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Mu, .Upsilon, .Sigma, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 95 ∧ verseTotal .Greek v1_5 = 10094 := ⟨rfl, rfl⟩

/-- Matthew 13:12 (Pym 81, 9682). -/
def v1_6 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 81 ∧ verseTotal .Greek v1_6 = 9682 := ⟨rfl, rfl⟩

/-- Matthew 13:13 (Pym 90, 10713). -/
def v1_7 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 90 ∧ verseTotal .Greek v1_7 = 10713 := ⟨rfl, rfl⟩

/-- Matthew 13:14 (Pym 101, 9859). -/
def v1_8 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Pi, .Lambda, .Eta, .Rho, .Omicron, .Upsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Iota, .Delta, .Eta, .Tau, .Epsilon]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 101 ∧ verseTotal .Greek v1_8 = 9859 := ⟨rfl, rfl⟩

/-- Matthew 13:15 (Pym 179, 25288). -/
def v1_9 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Chi, .Upsilon, .Nu, .Theta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Beta, .Alpha, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Mu, .Mu, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 179 ∧ verseTotal .Greek v1_9 = 25288 := ⟨rfl, rfl⟩

/-- Matthew 13:16 (Pym 60, 7912). -/
def v1_10 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Omega, .Tau, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 60 ∧ verseTotal .Greek v1_10 = 7912 := ⟨rfl, rfl⟩

/-- Matthew 13:17 (Pym 107, 8137). -/
def v1_11 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Delta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 107 ∧ verseTotal .Greek v1_11 = 8137 := ⟨rfl, rfl⟩

/-- Matthew 13:18 (Pym 41, 4658). -/
def v1_12 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 41 ∧ verseTotal .Greek v1_12 = 4658 := ⟨rfl, rfl⟩

/-- Matthew 13:19 (Pym 130, 12406). -/
def v1_13 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Sigma, .Pi, .Alpha, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 130 ∧ verseTotal .Greek v1_13 = 12406 := ⟨rfl, rfl⟩

/-- Matthew 13:20 (Pym 77, 10115). -/
def v1_14 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega, .Delta, .Eta],
    [.Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 77 ∧ verseTotal .Greek v1_14 = 10115 := ⟨rfl, rfl⟩

/-- Matthew 13:21 (Pym 95, 10166). -/
def v1_15 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Rho, .Iota, .Zeta, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Eta],
    [.Delta, .Iota, .Omega, .Gamma, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 95 ∧ verseTotal .Greek v1_15 = 10166 := ⟨rfl, rfl⟩

/-- Matthew 13:22 (Pym 127, 13930). -/
def v1_16 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Alpha, .SigmaFinal],
    [.Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Epsilon, .Rho, .Iota, .Mu, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Pi, .Alpha, .Tau, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Pi, .Nu, .Iota, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 127 ∧ verseTotal .Greek v1_16 = 13930 := ⟨rfl, rfl⟩

/-- Matthew 13:23 (Pym 114, 9442). -/
def v1_17 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Lambda, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Sigma, .Pi, .Alpha, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Delta, .Eta],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Phi, .Omicron, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 114 ∧ verseTotal .Greek v1_17 = 9442 := ⟨rfl, rfl⟩

/-- Matthew 13:24 (Pym 100, 13656). -/
def v1_18 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omega, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 100 ∧ verseTotal .Greek v1_18 = 13656 := ⟨rfl, rfl⟩

/-- Matthew 13:25 (Pym 91, 9713). -/
def v1_19 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Upsilon, .Delta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha],
    [.Alpha, .Nu, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 91 ∧ verseTotal .Greek v1_19 = 9713 := ⟨rfl, rfl⟩

/-- Matthew 13:26 (Pym 60, 5032). -/
def v1_20 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Beta, .Lambda, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Phi, .Alpha, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 60 ∧ verseTotal .Greek v1_20 = 5032 := ⟨rfl, rfl⟩

/-- Matthew 13:27 (Pym 103, 12889). -/
def v1_21 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 103 ∧ verseTotal .Greek v1_21 = 12889 := ⟨rfl, rfl⟩

/-- Matthew 13:28 (Pym 94, 12228). -/
def v1_22 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Xi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 94 ∧ verseTotal .Greek v1_22 = 12228 := ⟨rfl, rfl⟩

/-- Matthew 13:29 (Pym 63, 7028). -/
def v1_23 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Kappa, .Rho, .Iota, .Zeta, .Omega, .Sigma, .Eta, .Tau, .Epsilon],
    [.Alpha, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 63 ∧ verseTotal .Greek v1_23 = 7028 := ⟨rfl, rfl⟩

/-- Matthew 13:30 (Pym 182, 21081). -/
def v1_24 : VerseOf .Greek := [
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Upsilon, .Xi, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Epsilon, .Chi, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Xi, .Alpha, .Tau, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Alpha, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 182 ∧ verseTotal .Greek v1_24 = 21081 := ⟨rfl, rfl⟩

/-- Matthew 13:31 (Pym 112, 14526). -/
def v1_25 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omega],
    [.Sigma, .Iota, .Nu, .Alpha, .Pi, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 112 ∧ verseTotal .Greek v1_25 = 14526 := ⟨rfl, rfl⟩

/-- Matthew 13:32 (Pym 148, 17859). -/
def v1_26 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Xi, .Eta, .Theta, .Eta],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Alpha, .Chi, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omicron, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Kappa, .Eta, .Nu, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 148 ∧ verseTotal .Greek v1_26 = 17859 := ⟨rfl, rfl⟩

/-- Matthew 13:33 (Pym 117, 13526). -/
def v1_27 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Zeta, .Upsilon, .Mu, .Eta],
    [.Eta, .Nu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Epsilon, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Zeta, .Upsilon, .Mu, .Omega, .Theta, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 117 ∧ verseTotal .Greek v1_27 = 13526 := ⟨rfl, rfl⟩

/-- Matthew 13:34 (Pym 81, 8655). -/
def v1_28 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 81 ∧ verseTotal .Greek v1_28 = 8655 := ⟨rfl, rfl⟩

/-- Matthew 13:35 (Pym 99, 10955). -/
def v1_29 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Epsilon, .Upsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 99 ∧ verseTotal .Greek v1_29 = 10955 := ⟨rfl, rfl⟩

/-- Matthew 13:36 (Pym 119, 14280). -/
def v1_30 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Sigma, .Alpha, .Phi, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 119 ∧ verseTotal .Greek v1_30 = 14280 := ⟨rfl, rfl⟩

/-- Matthew 13:37 (Pym 60, 6611). -/
def v1_31 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 60 ∧ verseTotal .Greek v1_31 = 6611 := ⟨rfl, rfl⟩

/-- Matthew 13:38 (Pym 95, 8115). -/
def v1_32 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 95 ∧ verseTotal .Greek v1_32 = 8115 := ⟨rfl, rfl⟩

/-- Matthew 13:39 (Pym 90, 7984). -/
def v1_33 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 90 ∧ verseTotal .Greek v1_33 = 7984 := ⟨rfl, rfl⟩

/-- Matthew 13:40 (Pym 73, 9595). -/
def v1_34 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Zeta, .Iota, .Zeta, .Alpha, .Nu, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 73 ∧ verseTotal .Greek v1_34 = 9595 := ⟨rfl, rfl⟩

/-- Matthew 13:41 (Pym 116, 14035). -/
def v1_35 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 116 ∧ verseTotal .Greek v1_35 = 14035 := ⟨rfl, rfl⟩

/-- Matthew 13:42 (Pym 77, 9405). -/
def v1_36 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Mu, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 77 ∧ verseTotal .Greek v1_36 = 9405 := ⟨rfl, rfl⟩

/-- Matthew 13:43 (Pym 73, 11710). -/
def v1_37 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Mu, .Psi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Omega, .Tau, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Omega]
  ]
theorem v1_37_pair : verseCount .Greek v1_37 = 73 ∧ verseTotal .Greek v1_37 = 11710 := ⟨rfl, rfl⟩

/-- Matthew 13:44 (Pym 147, 19389). -/
def v1_38 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omega],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Gamma, .Rho, .Omega],
    [.Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v1_38_pair : verseCount .Greek v1_38 = 147 ∧ verseTotal .Greek v1_38 = 19389 := ⟨rfl, rfl⟩

/-- Matthew 13:45 (Pym 71, 9372). -/
def v1_39 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Omega],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_39_pair : verseCount .Greek v1_39 = 71 ∧ verseTotal .Greek v1_39 = 9372 := ⟨rfl, rfl⟩

/-- Matthew 13:46 (Pym 73, 7061). -/
def v1_40 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Iota, .Mu, .Omicron, .Nu],
    [.Mu, .Alpha, .Rho, .Gamma, .Alpha, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_40_pair : verseCount .Greek v1_40 = 73 ∧ verseTotal .Greek v1_40 = 7061 := ⟨rfl, rfl⟩

/-- Matthew 13:47 (Pym 90, 8243). -/
def v1_41 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Sigma, .Alpha, .Gamma, .Eta, .Nu, .Eta],
    [.Beta, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Eta]
  ]
theorem v1_41_pair : verseCount .Greek v1_41 = 90 ∧ verseTotal .Greek v1_41 = 8243 := ⟨rfl, rfl⟩

/-- Matthew 13:48 (Pym 93, 6912). -/
def v1_42 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Alpha, .Nu, .Alpha, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Eta],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Sigma, .Alpha, .Pi, .Rho, .Alpha],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v1_42_pair : verseCount .Greek v1_42 = 93 ∧ verseTotal .Greek v1_42 = 6912 := ⟨rfl, rfl⟩

/-- Matthew 13:49 (Pym 95, 13064). -/
def v1_43 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Omicron, .Rho, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_43_pair : verseCount .Greek v1_43 = 95 ∧ verseTotal .Greek v1_43 = 13064 := ⟨rfl, rfl⟩

/-- Matthew 13:50 (Pym 77, 9405). -/
def v1_44 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Mu, .Iota, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_44_pair : verseCount .Greek v1_44 = 77 ∧ verseTotal .Greek v1_44 = 9405 := ⟨rfl, rfl⟩

/-- Matthew 13:51 (Pym 33, 4748). -/
def v1_45 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Iota]
  ]
theorem v1_45_pair : verseCount .Greek v1_45 = 33 ∧ verseTotal .Greek v1_45 = 4748 := ⟨rfl, rfl⟩

/-- Matthew 13:52 (Pym 140, 15886). -/
def v1_46 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Alpha, .Iota, .Alpha]
  ]
theorem v1_46_pair : verseCount .Greek v1_46 = 140 ∧ verseTotal .Greek v1_46 = 15886 := ⟨rfl, rfl⟩

/-- Matthew 13:53 (Pym 60, 5202). -/
def v1_47 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu]
  ]
theorem v1_47_pair : verseCount .Greek v1_47 = 60 ∧ verseTotal .Greek v1_47 = 5202 := ⟨rfl, rfl⟩

/-- Matthew 13:54 (Pym 122, 16126). -/
def v1_48 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Sigma, .Omicron, .Phi, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_48_pair : verseCount .Greek v1_48 = 122 ∧ verseTotal .Greek v1_48 = 16126 := ⟨rfl, rfl⟩

/-- Matthew 13:55 (Pym 105, 14862). -/
def v1_49 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Kappa, .Tau, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v1_49_pair : verseCount .Greek v1_49 = 105 ∧ verseTotal .Greek v1_49 = 14862 := ⟨rfl, rfl⟩

/-- Matthew 13:56 (Pym 62, 8148). -/
def v1_50 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v1_50_pair : verseCount .Greek v1_50 = 62 ∧ verseTotal .Greek v1_50 = 8148 := ⟨rfl, rfl⟩

/-- Matthew 13:57 (Pym 97, 10052). -/
def v1_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_51_pair : verseCount .Greek v1_51 = 97 ∧ verseTotal .Greek v1_51 = 10052 := ⟨rfl, rfl⟩

/-- Matthew 13:58 (Pym 51, 4686). -/
def v1_52 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_52_pair : verseCount .Greek v1_52 = 51 ∧ verseTotal .Greek v1_52 = 4686 := ⟨rfl, rfl⟩

/-- Matthew 14:1 (Pym 52, 7729). -/
def v1_53 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Omicron],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Omicron, .Eta, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_53_pair : verseCount .Greek v1_53 = 52 ∧ verseTotal .Greek v1_53 = 7729 := ⟨rfl, rfl⟩

/-- Matthew 14:2 (Pym 110, 13964). -/
def v1_54 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Rho, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_54_pair : verseCount .Greek v1_54 = 110 ∧ verseTotal .Greek v1_54 = 13964 := ⟨rfl, rfl⟩

/-- Matthew 14:3 (Pym 101, 12038). -/
def v1_55 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Rho, .Omega, .Delta, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Delta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Alpha, .Pi, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Delta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_55_pair : verseCount .Greek v1_55 = 101 ∧ verseTotal .Greek v1_55 = 12038 := ⟨rfl, rfl⟩

/-- Matthew 14:4 (Pym 44, 5721). -/
def v1_56 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_56_pair : verseCount .Greek v1_56 = 44 ∧ verseTotal .Greek v1_56 = 5721 := ⟨rfl, rfl⟩

/-- Matthew 14:5 (Pym 61, 8187). -/
def v1_57 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu]
  ]
theorem v1_57_pair : verseCount .Greek v1_57 = 61 ∧ verseTotal .Greek v1_57 = 8187 := ⟨rfl, rfl⟩

/-- Matthew 14:6 (Pym 82, 12449). -/
def v1_58 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Omega, .Rho, .Chi, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Eta, .Rho, .Omega, .Delta, .Eta]
  ]
theorem v1_58_pair : verseCount .Greek v1_58 = 82 ∧ verseTotal .Greek v1_58 = 12449 := ⟨rfl, rfl⟩

/-- Matthew 14:7 (Pym 46, 4624). -/
def v1_59 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Omicron, .Rho, .Kappa, .Omicron, .Upsilon],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_59_pair : verseCount .Greek v1_59 = 46 ∧ verseTotal .Greek v1_59 = 4624 := ⟨rfl, rfl⟩

/-- Matthew 14:8 (Pym 85, 10115). -/
def v1_60 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Theta, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_60_pair : verseCount .Greek v1_60 = 85 ∧ verseTotal .Greek v1_60 = 10115 := ⟨rfl, rfl⟩

/-- Matthew 14:9 (Pym 71, 6911). -/
def v1_61 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Pi, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Rho, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_61_pair : verseCount .Greek v1_61 = 71 ∧ verseTotal .Greek v1_61 = 6911 := ⟨rfl, rfl⟩

/-- Matthew 14:10 (Pym 41, 4675). -/
def v1_62 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta]
  ]
theorem v1_62_pair : verseCount .Greek v1_62 = 41 ∧ verseTotal .Greek v1_62 = 4675 := ⟨rfl, rfl⟩

/-- Matthew 14:11 (Pym 69, 6995). -/
def v1_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta],
    [.Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Iota, .Nu, .Alpha, .Kappa, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Rho, .Alpha, .Sigma, .Iota, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_63_pair : verseCount .Greek v1_63 = 69 ∧ verseTotal .Greek v1_63 = 6995 := ⟨rfl, rfl⟩

/-- Matthew 14:12 (Pym 82, 8817). -/
def v1_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Tau, .Omega, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Psi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_64_pair : verseCount .Greek v1_64 = 82 ∧ verseTotal .Greek v1_64 = 8817 := ⟨rfl, rfl⟩

/-- Matthew 14:13 (Pym 113, 13222). -/
def v1_65 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Zeta, .Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .Nu]
  ]
theorem v1_65_pair : verseCount .Greek v1_65 = 113 ∧ verseTotal .Greek v1_65 = 13222 := ⟨rfl, rfl⟩

/-- Matthew 14:14 (Pym 80, 10390). -/
def v1_66 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Rho, .Omega, .Sigma, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_66_pair : verseCount .Greek v1_66 = 80 ∧ verseTotal .Greek v1_66 = 10390 := ⟨rfl, rfl⟩

/-- Matthew 14:15 (Pym 147, 17166). -/
def v1_67 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Delta, .Eta],
    [.Pi, .Alpha, .Rho, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Rho, .Omega, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v1_67_pair : verseCount .Greek v1_67 = 147 ∧ verseTotal .Greek v1_67 = 17166 := ⟨rfl, rfl⟩

/-- Matthew 14:16 (Pym 64, 7443). -/
def v1_68 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Delta, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_68_pair : verseCount .Greek v1_68 = 64 ∧ verseTotal .Greek v1_68 = 7443 := ⟨rfl, rfl⟩

/-- Matthew 14:17 (Pym 55, 7726). -/
def v1_69 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal]
  ]
theorem v1_69_pair : verseCount .Greek v1_69 = 55 ∧ verseTotal .Greek v1_69 = 7726 := ⟨rfl, rfl⟩

/-- Matthew 14:18 (Pym 26, 3444). -/
def v1_70 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_70_pair : verseCount .Greek v1_70 = 26 ∧ verseTotal .Greek v1_70 = 3444 := ⟨rfl, rfl⟩

/-- Matthew 14:19 (Pym 169, 21598). -/
def v1_71 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Lambda, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Omicron, .Rho, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_71_pair : verseCount .Greek v1_71 = 169 ∧ verseTotal .Greek v1_71 = 21598 := ⟨rfl, rfl⟩

/-- Matthew 14:20 (Pym 82, 9730). -/
def v1_72 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_72_pair : verseCount .Greek v1_72 = 82 ∧ verseTotal .Greek v1_72 = 9730 := ⟨rfl, rfl⟩

/-- Matthew 14:21 (Pym 64, 7998). -/
def v1_73 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omega, .Nu]
  ]
theorem v1_73_pair : verseCount .Greek v1_73 = 64 ∧ verseTotal .Greek v1_73 = 7998 := ⟨rfl, rfl⟩

/-- Matthew 14:22 (Pym 93, 10554). -/
def v1_74 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Beta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_74_pair : verseCount .Greek v1_74 = 93 ∧ verseTotal .Greek v1_74 = 10554 := ⟨rfl, rfl⟩

/-- Matthew 14:23 (Pym 82, 7925). -/
def v1_75 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_75_pair : verseCount .Greek v1_75 = 82 ∧ verseTotal .Greek v1_75 = 7925 := ⟨rfl, rfl⟩

/-- Matthew 14:24 (Pym 90, 9546). -/
def v1_76 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Eta, .Delta, .Eta],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v1_76_pair : verseCount .Greek v1_76 = 90 ∧ verseTotal .Greek v1_76 = 9546 := ⟨rfl, rfl⟩

/-- Matthew 14:25 (Pym 62, 7824). -/
def v1_77 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v1_77_pair : verseCount .Greek v1_77 = 62 ∧ verseTotal .Greek v1_77 = 7824 := ⟨rfl, rfl⟩

/-- Matthew 14:26 (Pym 105, 10774). -/
def v1_78 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Alpha, .Nu, .Tau, .Alpha, .Sigma, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu]
  ]
theorem v1_78_pair : verseCount .Greek v1_78 = 105 ∧ verseTotal .Greek v1_78 = 10774 := ⟨rfl, rfl⟩

/-- Matthew 14:27 (Pym 58, 6531). -/
def v1_79 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_79_pair : verseCount .Greek v1_79 = 58 ∧ verseTotal .Greek v1_79 = 6531 := ⟨rfl, rfl⟩

/-- Matthew 14:28 (Pym 71, 6846). -/
def v1_80 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Upsilon, .Delta, .Alpha, .Tau, .Alpha]
  ]
theorem v1_80_pair : verseCount .Greek v1_80 = 71 ∧ verseTotal .Greek v1_80 = 6846 := ⟨rfl, rfl⟩

/-- Matthew 14:29 (Pym 83, 6857). -/
def v1_81 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Upsilon, .Delta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_81_pair : verseCount .Greek v1_81 = 83 ∧ verseTotal .Greek v1_81 = 6857 := ⟨rfl, rfl⟩

/-- Matthew 14:30 (Pym 82, 8295). -/
def v1_82 : VerseOf .Greek := [
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Nu],
    [.Iota, .Sigma, .Chi, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Nu, .Tau, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon]
  ]
theorem v1_82_pair : verseCount .Greek v1_82 = 82 ∧ verseTotal .Greek v1_82 = 8295 := ⟨rfl, rfl⟩

/-- Matthew 14:31 (Pym 81, 9529). -/
def v1_83 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Delta, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v1_83_pair : verseCount .Greek v1_83 = 81 ∧ verseTotal .Greek v1_83 = 9529 := ⟨rfl, rfl⟩

/-- Matthew 14:32 (Pym 43, 4599). -/
def v1_84 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v1_84_pair : verseCount .Greek v1_84 = 43 ∧ verseTotal .Greek v1_84 = 4599 := ⟨rfl, rfl⟩

/-- Matthew 14:33 (Pym 53, 7809). -/
def v1_85 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota]
  ]
theorem v1_85_pair : verseCount .Greek v1_85 = 53 ∧ verseTotal .Greek v1_85 = 7809 := ⟨rfl, rfl⟩

/-- Matthew 14:34 (Pym 43, 2606). -/
def v1_86 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Pi, .Epsilon, .Rho, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Alpha, .Rho, .Epsilon, .Tau]
  ]
theorem v1_86_pair : verseCount .Greek v1_86 = 43 ∧ verseTotal .Greek v1_86 = 2606 := ⟨rfl, rfl⟩

/-- Matthew 14:35 (Pym 117, 13679). -/
def v1_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Chi, .Omega, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_87_pair : verseCount .Greek v1_87 = 117 ∧ verseTotal .Greek v1_87 = 13679 := ⟨rfl, rfl⟩

/-- Matthew 14:36 (Pym 83, 11031). -/
def v1_88 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Psi, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Alpha, .Sigma, .Pi, .Epsilon, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Eta, .Psi, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Epsilon, .Sigma, .Omega, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_88_pair : verseCount .Greek v1_88 = 83 ∧ verseTotal .Greek v1_88 = 11031 := ⟨rfl, rfl⟩

/-- Matthew 15:1 (Pym 67, 8271). -/
def v1_89 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_89_pair : verseCount .Greek v1_89 = 67 ∧ verseTotal .Greek v1_89 = 8271 := ⟨rfl, rfl⟩

/-- Matthew 15:2 (Pym 101, 13124). -/
def v1_90 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Nu, .Iota, .Pi, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_90_pair : verseCount .Greek v1_90 = 101 ∧ verseTotal .Greek v1_90 = 13124 := ⟨rfl, rfl⟩

/-- Matthew 15:3 (Pym 84, 7585). -/
def v1_91 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_91_pair : verseCount .Greek v1_91 = 84 ∧ verseTotal .Greek v1_91 = 7585 := ⟨rfl, rfl⟩

/-- Matthew 15:4 (Pym 79, 8125). -/
def v1_92 : VerseOf .Greek := [
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Alpha, .Tau, .Omega]
  ]
theorem v1_92_pair : verseCount .Greek v1_92 = 79 ∧ verseTotal .Greek v1_92 = 8125 := ⟨rfl, rfl⟩

/-- Matthew 15:5 (Pym 59, 7091). -/
def v1_93 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Eta],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Xi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal]
  ]
theorem v1_93_pair : verseCount .Greek v1_93 = 59 ∧ verseTotal .Greek v1_93 = 7091 := ⟨rfl, rfl⟩

/-- Matthew 15:6 (Pym 71, 9110). -/
def v1_94 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_94_pair : verseCount .Greek v1_94 = 71 ∧ verseTotal .Greek v1_94 = 9110 := ⟨rfl, rfl⟩

/-- Matthew 15:7 (Pym 45, 6558). -/
def v1_95 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v1_95_pair : verseCount .Greek v1_95 = 45 ∧ verseTotal .Greek v1_95 = 6558 := ⟨rfl, rfl⟩

/-- Matthew 15:8 (Pym 59, 7448). -/
def v1_96 : VerseOf .Greek := [
    [.Omicron],
    [.Lambda, .Alpha, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Lambda, .Epsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon],
    [.Tau, .Iota, .Mu, .Alpha],
    [.Eta],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Rho, .Omega],
    [.Alpha, .Pi, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_96_pair : verseCount .Greek v1_96 = 59 ∧ verseTotal .Greek v1_96 = 7448 := ⟨rfl, rfl⟩

/-- Matthew 15:9 (Pym 56, 5054). -/
def v1_97 : VerseOf .Greek := [
    [.Mu, .Alpha, .Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon, .Beta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Alpha, .Lambda, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v1_97_pair : verseCount .Greek v1_97 = 56 ∧ verseTotal .Greek v1_97 = 5054 := ⟨rfl, rfl⟩

/-- Matthew 15:10 (Pym 54, 5276). -/
def v1_98 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Iota, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_98_pair : verseCount .Greek v1_98 = 54 ∧ verseTotal .Greek v1_98 = 5276 := ⟨rfl, rfl⟩

/-- Matthew 15:11 (Pym 97, 11374). -/
def v1_99 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v1_99_pair : verseCount .Greek v1_99 = 97 ∧ verseTotal .Greek v1_99 = 11374 := ⟨rfl, rfl⟩

/-- Matthew 15:12 (Pym 89, 8838). -/
def v1_100 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_100_pair : verseCount .Greek v1_100 = 89 ∧ verseTotal .Greek v1_100 = 8838 := ⟨rfl, rfl⟩

/-- Matthew 15:13 (Pym 73, 8160). -/
def v1_101 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Phi, .Upsilon, .Tau, .Epsilon, .Iota, .Alpha],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Iota, .Zeta, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_101_pair : verseCount .Greek v1_101 = 73 ∧ verseTotal .Greek v1_101 = 8160 := ⟨rfl, rfl⟩

/-- Matthew 15:14 (Pym 84, 12098). -/
def v1_102 : VerseOf .Greek := [
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Delta, .Eta, .Gamma, .Omicron, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omega, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Omicron, .Delta, .Eta, .Gamma, .Eta],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Omicron, .Theta, .Upsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Sigma, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_102_pair : verseCount .Greek v1_102 = 84 ∧ verseTotal .Greek v1_102 = 12098 := ⟨rfl, rfl⟩

/-- Matthew 15:15 (Pym 56, 5778). -/
def v1_103 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Rho, .Alpha, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_103_pair : verseCount .Greek v1_103 = 56 ∧ verseTotal .Greek v1_103 = 5778 := ⟨rfl, rfl⟩

/-- Matthew 15:16 (Pym 33, 2580). -/
def v1_104 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Kappa, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_104_pair : verseCount .Greek v1_104 = 33 ∧ verseTotal .Greek v1_104 = 2580 := ⟨rfl, rfl⟩

/-- Matthew 15:17 (Pym 82, 8532). -/
def v1_105 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .Nu],
    [.Chi, .Omega, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Delta, .Rho, .Omega, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_105_pair : verseCount .Greek v1_105 = 82 ∧ verseTotal .Greek v1_105 = 8532 := ⟨rfl, rfl⟩

/-- Matthew 15:18 (Pym 74, 7004). -/
def v1_106 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v1_106_pair : verseCount .Greek v1_106 = 74 ∧ verseTotal .Greek v1_106 = 7004 := ⟨rfl, rfl⟩

/-- Matthew 15:19 (Pym 94, 7936). -/
def v1_107 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Sigma, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Iota],
    [.Phi, .Omicron, .Nu, .Omicron, .Iota],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Iota, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha, .Iota],
    [.Kappa, .Lambda, .Omicron, .Pi, .Alpha, .Iota],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .Iota]
  ]
theorem v1_107_pair : verseCount .Greek v1_107 = 94 ∧ verseTotal .Greek v1_107 = 7936 := ⟨rfl, rfl⟩

/-- Matthew 15:20 (Pym 75, 9333). -/
def v1_108 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Nu, .Iota, .Pi, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Omicron, .Iota, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu]
  ]
theorem v1_108_pair : verseCount .Greek v1_108 = 75 ∧ verseTotal .Greek v1_108 = 9333 := ⟨rfl, rfl⟩

/-- Matthew 15:21 (Pym 58, 7175). -/
def v1_109 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Tau, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_109_pair : verseCount .Greek v1_109 = 58 ∧ verseTotal .Greek v1_109 = 7175 := ⟨rfl, rfl⟩

/-- Matthew 15:22 (Pym 111, 11573). -/
def v1_110 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Chi, .Alpha, .Nu, .Alpha, .Nu, .Alpha, .Iota, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Rho, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_110_pair : verseCount .Greek v1_110 = 111 ∧ verseTotal .Greek v1_110 = 11573 := ⟨rfl, rfl⟩

/-- Matthew 15:23 (Pym 105, 11221). -/
def v1_111 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Tau, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Theta, .Epsilon, .Nu],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v1_111_pair : verseCount .Greek v1_111 = 105 ∧ verseTotal .Greek v1_111 = 11221 := ⟨rfl, rfl⟩

/-- Matthew 15:24 (Pym 68, 5634). -/
def v1_112 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Lambda, .Omicron, .Tau, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v1_112_pair : verseCount .Greek v1_112 = 68 ∧ verseTotal .Greek v1_112 = 5634 := ⟨rfl, rfl⟩

/-- Matthew 15:25 (Pym 45, 4641). -/
def v1_113 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Beta, .Omicron, .Eta, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_113_pair : verseCount .Greek v1_113 = 45 ∧ verseTotal .Greek v1_113 = 4641 := ⟨rfl, rfl⟩

/-- Matthew 15:26 (Pym 76, 6944). -/
def v1_114 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_114_pair : verseCount .Greek v1_114 = 76 ∧ verseTotal .Greek v1_114 = 6944 := ⟨rfl, rfl⟩

/-- Matthew 15:27 (Pym 89, 13822). -/
def v1_115 : VerseOf .Greek := [
    [.Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Kappa, .Upsilon, .Nu, .Alpha, .Rho, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Psi, .Iota, .Chi, .Iota, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Pi, .Tau, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_115_pair : verseCount .Greek v1_115 = 89 ∧ verseTotal .Greek v1_115 = 13822 := ⟨rfl, rfl⟩

/-- Matthew 15:28 (Pym 108, 12403). -/
def v1_116 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omega],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta, .Tau, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omega, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Theta, .Eta],
    [.Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal]
  ]
theorem v1_116_pair : verseCount .Greek v1_116 = 108 ∧ verseTotal .Greek v1_116 = 12403 := ⟨rfl, rfl⟩

/-- Matthew 15:29 (Pym 85, 5334). -/
def v1_117 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Eta, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_117_pair : verseCount .Greek v1_117 = 85 ∧ verseTotal .Greek v1_117 = 5334 := ⟨rfl, rfl⟩

/-- Matthew 15:30 (Pym 140, 22498). -/
def v1_118 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Omega, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Chi, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Rho, .Iota, .Psi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_118_pair : verseCount .Greek v1_118 = 140 ∧ verseTotal .Greek v1_118 = 22498 := ⟨rfl, rfl⟩

/-- Matthew 15:31 (Pym 122, 16517). -/
def v1_119 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Omega, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Gamma, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v1_119_pair : verseCount .Greek v1_119 = 122 ∧ verseTotal .Greek v1_119 = 16517 := ⟨rfl, rfl⟩

/-- Matthew 15:32 (Pym 175, 21175). -/
def v1_120 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Iota],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Mu, .Eta, .Pi, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Lambda, .Upsilon, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega]
  ]
theorem v1_120_pair : verseCount .Greek v1_120 = 175 ∧ verseTotal .Greek v1_120 = 21175 := ⟨rfl, rfl⟩

/-- Matthew 15:33 (Pym 79, 10058). -/
def v1_121 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Rho, .Eta, .Mu, .Iota, .Alpha],
    [.Alpha, .Rho, .Tau, .Omicron, .Iota],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_121_pair : verseCount .Greek v1_121 = 79 ∧ verseTotal .Greek v1_121 = 10058 := ⟨rfl, rfl⟩

/-- Matthew 15:34 (Pym 66, 6829). -/
def v1_122 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Alpha],
    [.Iota, .Chi, .Theta, .Upsilon, .Delta, .Iota, .Alpha]
  ]
theorem v1_122_pair : verseCount .Greek v1_122 = 66 ∧ verseTotal .Greek v1_122 = 6829 := ⟨rfl, rfl⟩

/-- Matthew 15:35 (Pym 38, 3981). -/
def v1_123 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omega],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v1_123_pair : verseCount .Greek v1_123 = 38 ∧ verseTotal .Greek v1_123 = 3981 := ⟨rfl, rfl⟩

/-- Matthew 15:36 (Pym 97, 10799). -/
def v1_124 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Chi, .Theta, .Upsilon, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_124_pair : verseCount .Greek v1_124 = 97 ∧ verseTotal .Greek v1_124 = 10799 := ⟨rfl, rfl⟩

/-- Matthew 15:37 (Pym 80, 8957). -/
def v1_125 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Chi, .Omicron, .Rho, .Tau, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Sigma, .Pi, .Upsilon, .Rho, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Lambda, .Eta, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_125_pair : verseCount .Greek v1_125 = 80 ∧ verseTotal .Greek v1_125 = 8957 := ⟨rfl, rfl⟩

/-- Matthew 15:38 (Pym 60, 7253). -/
def v1_126 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Theta, .Iota, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omega, .Nu]
  ]
theorem v1_126_pair : verseCount .Greek v1_126 = 60 ∧ verseTotal .Greek v1_126 = 7253 := ⟨rfl, rfl⟩

/-- Matthew 15:39 (Pym 61, 5248). -/
def v1_127 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Iota, .Alpha],
    [.Mu, .Alpha, .Gamma, .Alpha, .Delta, .Alpha, .Nu]
  ]
theorem v1_127_pair : verseCount .Greek v1_127 = 61 ∧ verseTotal .Greek v1_127 = 5248 := ⟨rfl, rfl⟩

/-- Matthew 16:1 (Pym 100, 9589). -/
def v1_128 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_128_pair : verseCount .Greek v1_128 = 100 ∧ verseTotal .Greek v1_128 = 9589 := ⟨rfl, rfl⟩

/-- Matthew 16:2 (Pym 68, 5663). -/
def v1_129 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Upsilon, .Delta, .Iota, .Alpha],
    [.Pi, .Upsilon, .Rho, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_129_pair : verseCount .Greek v1_129 = 68 ∧ verseTotal .Greek v1_129 = 5663 := ⟨rfl, rfl⟩

/-- Matthew 16:3 (Pym 118, 15851). -/
def v1_130 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Upsilon, .Rho, .Rho, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Tau, .Upsilon, .Gamma, .Nu, .Alpha, .Zeta, .Omega, .Nu],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_130_pair : verseCount .Greek v1_130 = 118 ∧ verseTotal .Greek v1_130 = 15851 := ⟨rfl, rfl⟩

/-- Matthew 16:4 (Pym 104, 8927). -/
def v1_131 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Lambda, .Iota, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_131_pair : verseCount .Greek v1_131 = 104 ∧ verseTotal .Greek v1_131 = 8927 := ⟨rfl, rfl⟩

/-- Matthew 16:5 (Pym 52, 3759). -/
def v1_132 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Lambda, .Alpha, .Theta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_132_pair : verseCount .Greek v1_132 = 52 ∧ verseTotal .Greek v1_132 = 3759 := ⟨rfl, rfl⟩

/-- Matthew 16:6 (Pym 74, 9697). -/
def v1_133 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_133_pair : verseCount .Greek v1_133 = 74 ∧ verseTotal .Greek v1_133 = 9697 := ⟨rfl, rfl⟩

/-- Matthew 16:7 (Pym 53, 4566). -/
def v1_134 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu]
  ]
theorem v1_134_pair : verseCount .Greek v1_134 = 53 ∧ verseTotal .Greek v1_134 = 4566 := ⟨rfl, rfl⟩

/-- Matthew 16:8 (Pym 72, 6687). -/
def v1_135 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_135_pair : verseCount .Greek v1_135 = 72 ∧ verseTotal .Greek v1_135 = 6687 := ⟨rfl, rfl⟩

/-- Matthew 16:9 (Pym 81, 11758). -/
def v1_136 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Phi, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_136_pair : verseCount .Greek v1_136 = 81 ∧ verseTotal .Greek v1_136 = 11758 := ⟨rfl, rfl⟩

/-- Matthew 16:10 (Pym 58, 8417). -/
def v1_137 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Rho, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Tau, .Epsilon, .Tau, .Rho, .Alpha, .Kappa, .Iota, .Sigma, .Chi, .Iota, .Lambda, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Sigma, .Alpha, .SigmaFinal],
    [.Sigma, .Pi, .Upsilon, .Rho, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_137_pair : verseCount .Greek v1_137 = 58 ∧ verseTotal .Greek v1_137 = 8417 := ⟨rfl, rfl⟩

/-- Matthew 16:11 (Pym 82, 12102). -/
def v1_138 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Nu, .Omicron, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_138_pair : verseCount .Greek v1_138 = 82 ∧ verseTotal .Greek v1_138 = 12102 := ⟨rfl, rfl⟩

/-- Matthew 16:12 (Pym 93, 13220). -/
def v1_139 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Zeta, .Upsilon, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_139_pair : verseCount .Greek v1_139 = 93 ∧ verseTotal .Greek v1_139 = 13220 := ⟨rfl, rfl⟩

/-- Matthew 16:13 (Pym 115, 15198). -/
def v1_140 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_140_pair : verseCount .Greek v1_140 = 115 ∧ verseTotal .Greek v1_140 = 15198 := ⟨rfl, rfl⟩

/-- Matthew 16:14 (Pym 76, 6841). -/
def v1_141 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Eta],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v1_141_pair : verseCount .Greek v1_141 = 76 ∧ verseTotal .Greek v1_141 = 6841 := ⟨rfl, rfl⟩

/-- Matthew 16:15 (Pym 35, 2528). -/
def v1_142 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota]
  ]
theorem v1_142_pair : verseCount .Greek v1_142 = 35 ∧ verseTotal .Greek v1_142 = 2528 := ⟨rfl, rfl⟩

/-- Matthew 16:16 (Pym 61, 8885). -/
def v1_143 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_143_pair : verseCount .Greek v1_143 = 61 ∧ verseTotal .Greek v1_143 = 8885 := ⟨rfl, rfl⟩

/-- Matthew 16:17 (Pym 107, 11266). -/
def v1_144 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Beta, .Alpha, .Rho, .Iota, .Omega, .Nu, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_144_pair : verseCount .Greek v1_144 = 107 ∧ verseTotal .Greek v1_144 = 11266 := ⟨rfl, rfl⟩

/-- Matthew 16:18 (Pym 101, 13001). -/
def v1_145 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Pi, .Epsilon, .Tau, .Rho, .Alpha],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Lambda, .Alpha, .Iota],
    [.Alpha, .Delta, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_145_pair : verseCount .Greek v1_145 = 101 ∧ verseTotal .Greek v1_145 = 13001 := ⟨rfl, rfl⟩

/-- Matthew 16:19 (Pym 137, 14660). -/
def v1_146 : VerseOf .Greek := [
    [.Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_146_pair : verseCount .Greek v1_146 = 137 ∧ verseTotal .Greek v1_146 = 14660 := ⟨rfl, rfl⟩

/-- Matthew 16:20 (Pym 64, 7558). -/
def v1_147 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_147_pair : verseCount .Greek v1_147 = 64 ∧ verseTotal .Greek v1_147 = 7558 := ⟨rfl, rfl⟩

/-- Matthew 16:21 (Pym 173, 16594). -/
def v1_148 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Kappa, .Nu, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Alpha, .Nu, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_148_pair : verseCount .Greek v1_148 = 173 ∧ verseTotal .Greek v1_148 = 16594 := ⟨rfl, rfl⟩

/-- Matthew 16:22 (Pym 81, 10333). -/
def v1_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Mu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Iota, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_149_pair : verseCount .Greek v1_149 = 81 ∧ verseTotal .Greek v1_149 = 10333 := ⟨rfl, rfl⟩

/-- Matthew 16:23 (Pym 95, 14341). -/
def v1_150 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v1_150_pair : verseCount .Greek v1_150 = 95 ∧ verseTotal .Greek v1_150 = 14341 := ⟨rfl, rfl⟩

/-- Matthew 16:24 (Pym 114, 14553). -/
def v1_151 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Alpha, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota, .Tau, .Omega],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_151_pair : verseCount .Greek v1_151 = 114 ∧ verseTotal .Greek v1_151 = 14553 := ⟨rfl, rfl⟩

/-- Matthew 16:25 (Pym 90, 12283). -/
def v1_152 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_152_pair : verseCount .Greek v1_152 = 90 ∧ verseTotal .Greek v1_152 = 12283 := ⟨rfl, rfl⟩

/-- Matthew 16:26 (Pym 109, 15960). -/
def v1_153 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Mu, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Tau, .Iota],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Alpha, .Lambda, .Lambda, .Alpha, .Gamma, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_153_pair : verseCount .Greek v1_153 = 109 ∧ verseTotal .Greek v1_153 = 15960 := ⟨rfl, rfl⟩

/-- Matthew 16:27 (Pym 113, 16294). -/
def v1_154 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Alpha, .Xi, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_154_pair : verseCount .Greek v1_154 = 113 ∧ verseTotal .Greek v1_154 = 16294 := ⟨rfl, rfl⟩

/-- Matthew 16:28 (Pym 120, 18977). -/
def v1_155 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Omega, .Nu],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_155_pair : verseCount .Greek v1_155 = 120 ∧ verseTotal .Greek v1_155 = 18977 := ⟨rfl, rfl⟩

/-- Matthew 17:1 (Pym 115, 11426). -/
def v1_156 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Psi, .Eta, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu]
  ]
theorem v1_156_pair : verseCount .Greek v1_156 = 115 ∧ verseTotal .Greek v1_156 = 11426 := ⟨rfl, rfl⟩

/-- Matthew 17:2 (Pym 95, 14866). -/
def v1_157 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Mu, .Omicron, .Rho, .Phi, .Omega, .Theta, .Eta],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Mu, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Omicron],
    [.Eta, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Alpha],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal]
  ]
theorem v1_157_pair : verseCount .Greek v1_157 = 95 ∧ verseTotal .Greek v1_157 = 14866 := ⟨rfl, rfl⟩

/-- Matthew 17:3 (Pym 51, 7973). -/
def v1_158 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omega, .Phi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_158_pair : verseCount .Greek v1_158 = 51 ∧ verseTotal .Greek v1_158 = 7973 := ⟨rfl, rfl⟩

/-- Matthew 17:4 (Pym 117, 11176). -/
def v1_159 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Omega, .Delta, .Epsilon],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu]
  ]
theorem v1_159_pair : verseCount .Greek v1_159 = 117 ∧ verseTotal .Greek v1_159 = 11176 := ⟨rfl, rfl⟩

/-- Matthew 17:5 (Pym 130, 18385). -/
def v1_160 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta],
    [.Phi, .Omega, .Tau, .Epsilon, .Iota, .Nu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Kappa, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Phi, .Epsilon, .Lambda, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega],
    [.Epsilon, .Upsilon, .Delta, .Omicron, .Kappa, .Eta, .Sigma, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_160_pair : verseCount .Greek v1_160 = 130 ∧ verseTotal .Greek v1_160 = 18385 := ⟨rfl, rfl⟩

/-- Matthew 17:6 (Pym 63, 6923). -/
def v1_161 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v1_161_pair : verseCount .Greek v1_161 = 63 ∧ verseTotal .Greek v1_161 = 6923 := ⟨rfl, rfl⟩

/-- Matthew 17:7 (Pym 61, 5655). -/
def v1_162 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Psi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_162_pair : verseCount .Greek v1_162 = 61 ∧ verseTotal .Greek v1_162 = 5655 := ⟨rfl, rfl⟩

/-- Matthew 17:8 (Pym 60, 7163). -/
def v1_163 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu]
  ]
theorem v1_163_pair : verseCount .Greek v1_163 = 60 ∧ verseTotal .Greek v1_163 = 7163 := ⟨rfl, rfl⟩

/-- Matthew 17:9 (Pym 113, 15267). -/
def v1_164 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Alpha, .Mu, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta]
  ]
theorem v1_164_pair : verseCount .Greek v1_164 = 113 ∧ verseTotal .Greek v1_164 = 15267 := ⟨rfl, rfl⟩

/-- Matthew 17:10 (Pym 83, 7901). -/
def v1_165 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .Nu],
    [.Delta, .Epsilon, .Iota],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu]
  ]
theorem v1_165_pair : verseCount .Greek v1_165 = 83 ∧ verseTotal .Greek v1_165 = 7901 := ⟨rfl, rfl⟩

/-- Matthew 17:11 (Pym 54, 3758). -/
def v1_166 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha]
  ]
theorem v1_166_pair : verseCount .Greek v1_166 = 54 ∧ verseTotal .Greek v1_166 = 3758 := ⟨rfl, rfl⟩

/-- Matthew 17:12 (Pym 119, 15186). -/
def v1_167 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Sigma, .Alpha],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_167_pair : verseCount .Greek v1_167 = 119 ∧ verseTotal .Greek v1_167 = 15186 := ⟨rfl, rfl⟩

/-- Matthew 17:13 (Pym 57, 7073). -/
def v1_168 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Kappa, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_168_pair : verseCount .Greek v1_168 = 57 ∧ verseTotal .Greek v1_168 = 7073 := ⟨rfl, rfl⟩

/-- Matthew 17:14 (Pym 58, 8977). -/
def v1_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Upsilon, .Pi, .Epsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_169_pair : verseCount .Greek v1_169 = 58 ∧ verseTotal .Greek v1_169 = 8977 := ⟨rfl, rfl⟩

/-- Matthew 17:15 (Pym 104, 10813). -/
def v1_170 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Epsilon, .Lambda, .Eta, .Nu, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Chi, .Epsilon, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Upsilon, .Delta, .Omega, .Rho]
  ]
theorem v1_170_pair : verseCount .Greek v1_170 = 104 ∧ verseTotal .Greek v1_170 = 10813 := ⟨rfl, rfl⟩

/-- Matthew 17:16 (Pym 64, 6099). -/
def v1_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota]
  ]
theorem v1_171_pair : verseCount .Greek v1_171 = 64 ∧ verseTotal .Greek v1_171 = 6099 := ⟨rfl, rfl⟩

/-- Matthew 17:17 (Pym 108, 12923). -/
def v1_172 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omega],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Alpha],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Xi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .Delta, .Epsilon]
  ]
theorem v1_172_pair : verseCount .Greek v1_172 = 108 ∧ verseTotal .Greek v1_172 = 12923 := ⟨rfl, rfl⟩

/-- Matthew 17:18 (Pym 87, 8390). -/
def v1_173 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal]
  ]
theorem v1_173_pair : verseCount .Greek v1_173 = 87 ∧ verseTotal .Greek v1_173 = 8390 := ⟨rfl, rfl⟩

/-- Matthew 17:19 (Pym 80, 7196). -/
def v1_174 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_174_pair : verseCount .Greek v1_174 = 80 ∧ verseTotal .Greek v1_174 = 7196 := ⟨rfl, rfl⟩

/-- Matthew 17:20 (Pym 149, 16401). -/
def v1_175 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Pi, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .SigmaFinal],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omicron, .Nu],
    [.Sigma, .Iota, .Nu, .Alpha, .Pi, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha],
    [.Epsilon, .Nu, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_175_pair : verseCount .Greek v1_175 = 149 ∧ verseTotal .Greek v1_175 = 16401 := ⟨rfl, rfl⟩

/-- Matthew 17:22 (Pym 101, 13479). -/
def v1_176 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v1_176_pair : verseCount .Greek v1_176 = 101 ∧ verseTotal .Greek v1_176 = 13479 := ⟨rfl, rfl⟩

/-- Matthew 17:23 (Pym 65, 5662). -/
def v1_177 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha]
  ]
theorem v1_177_pair : verseCount .Greek v1_177 = 65 ∧ verseTotal .Greek v1_177 = 5662 := ⟨rfl, rfl⟩

/-- Matthew 17:24 (Pym 107, 13122). -/
def v1_178 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Phi, .Alpha, .Rho, .Nu, .Alpha, .Omicron, .Upsilon, .Mu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Delta, .Rho, .Alpha, .Chi, .Mu, .Alpha],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Delta, .Rho, .Alpha, .Chi, .Mu, .Alpha]
  ]
theorem v1_178_pair : verseCount .Greek v1_178 = 107 ∧ verseTotal .Greek v1_178 = 13122 := ⟨rfl, rfl⟩

/-- Matthew 17:25 (Pym 149, 17863). -/
def v1_179 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Epsilon, .Phi, .Theta, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Lambda, .Eta],
    [.Eta],
    [.Kappa, .Eta, .Nu, .Sigma, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu]
  ]
theorem v1_179_pair : verseCount .Greek v1_179 = 149 ∧ verseTotal .Greek v1_179 = 17863 := ⟨rfl, rfl⟩

/-- Matthew 17:26 (Pym 64, 8047). -/
def v1_180 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Gamma, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Theta, .Epsilon, .Rho, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Upsilon, .Iota, .Omicron, .Iota]
  ]
theorem v1_180_pair : verseCount .Greek v1_180 = 64 ∧ verseTotal .Greek v1_180 = 8047 := ⟨rfl, rfl⟩

/-- Matthew 17:27 (Pym 160, 17163). -/
def v1_181 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Gamma, .Kappa, .Iota, .Sigma, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Nu],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Tau, .Eta, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_181_pair : verseCount .Greek v1_181 = 160 ∧ verseTotal .Greek v1_181 = 17163 := ⟨rfl, rfl⟩

/-- Matthew 18:1 (Pym 85, 10211). -/
def v1_182 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Omega, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v1_182_pair : verseCount .Greek v1_182 = 85 ∧ verseTotal .Greek v1_182 = 10211 := ⟨rfl, rfl⟩

/-- Matthew 18:2 (Pym 47, 5518). -/
def v1_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_183_pair : verseCount .Greek v1_183 = 47 ∧ verseTotal .Greek v1_183 = 5518 := ⟨rfl, rfl⟩

/-- Matthew 18:3 (Pym 91, 9447). -/
def v1_184 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v1_184_pair : verseCount .Greek v1_184 = 91 ∧ verseTotal .Greek v1_184 = 9447 := ⟨rfl, rfl⟩

/-- Matthew 18:4 (Pym 79, 12152). -/
def v1_185 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v1_185_pair : verseCount .Greek v1_185 = 79 ∧ verseTotal .Greek v1_185 = 12152 := ⟨rfl, rfl⟩

/-- Matthew 18:5 (Pym 56, 5466). -/
def v1_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_186_pair : verseCount .Greek v1_186 = 56 ∧ verseTotal .Greek v1_186 = 5466 := ⟨rfl, rfl⟩

/-- Matthew 18:6 (Pym 143, 19531). -/
def v1_187 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Eta],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Sigma, .Theta, .Eta],
    [.Mu, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Rho, .Alpha, .Chi, .Eta, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Omicron, .Nu, .Tau, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Lambda, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v1_187_pair : verseCount .Greek v1_187 = 143 ∧ verseTotal .Greek v1_187 = 19531 := ⟨rfl, rfl⟩

/-- Matthew 18:7 (Pym 90, 11962). -/
def v1_188 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Gamma, .Kappa, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Alpha],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Delta, .Iota],
    [.Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_188_pair : verseCount .Greek v1_188 = 90 ∧ verseTotal .Greek v1_188 = 11962 := ⟨rfl, rfl⟩

/-- Matthew 18:8 (Pym 153, 16945). -/
def v1_189 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Eta],
    [.Chi, .Epsilon, .Iota, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Omicron],
    [.Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Psi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Kappa, .Upsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Chi, .Omega, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Tau, .Omicron],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v1_189_pair : verseCount .Greek v1_189 = 153 ∧ verseTotal .Greek v1_189 = 16945 := ⟨rfl, rfl⟩

/-- Matthew 18:9 (Pym 144, 13076). -/
def v1_190 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Zeta, .Epsilon, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v1_190_pair : verseCount .Greek v1_190 = 144 ∧ verseTotal .Greek v1_190 = 13076 := ⟨rfl, rfl⟩

/-- Matthew 18:10 (Pym 129, 18123). -/
def v1_191 : VerseOf .Greek := [
    [.Omicron, .Rho, .Alpha, .Tau, .Epsilon],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Rho, .Omicron, .Nu, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_191_pair : verseCount .Greek v1_191 = 129 ∧ verseTotal .Greek v1_191 = 18123 := ⟨rfl, rfl⟩

/-- Matthew 18:12 (Pym 128, 12585). -/
def v1_192 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Lambda, .Alpha, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Alpha, .Phi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu, .Nu, .Epsilon, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_192_pair : verseCount .Greek v1_192 = 128 ∧ verseTotal .Greek v1_192 = 12585 := ⟨rfl, rfl⟩

/-- Matthew 18:13 (Pym 98, 8765). -/
def v1_193 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Nu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu, .Nu, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Pi, .Lambda, .Alpha, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_193_pair : verseCount .Greek v1_193 = 98 ∧ verseTotal .Greek v1_193 = 8765 := ⟨rfl, rfl⟩

/-- Matthew 18:14 (Pym 82, 12720). -/
def v1_194 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_194_pair : verseCount .Greek v1_194 = 82 ∧ verseTotal .Greek v1_194 = 12720 := ⟨rfl, rfl⟩

/-- Matthew 18:15 (Pym 102, 11252). -/
def v1_195 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Xi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Xi, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_195_pair : verseCount .Greek v1_195 = 102 ∧ verseTotal .Greek v1_195 = 11252 := ⟨rfl, rfl⟩

/-- Matthew 18:16 (Pym 81, 8569). -/
def v1_196 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Eta],
    [.Delta, .Upsilon, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Eta],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Theta, .Eta],
    [.Pi, .Alpha, .Nu],
    [.Rho, .Eta, .Mu, .Alpha]
  ]
theorem v1_196_pair : verseCount .Greek v1_196 = 81 ∧ verseTotal .Greek v1_196 = 8569 := ⟨rfl, rfl⟩

/-- Matthew 18:17 (Pym 94, 9989). -/
def v1_197 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Lambda, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Epsilon, .Theta, .Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Eta, .SigmaFinal]
  ]
theorem v1_197_pair : verseCount .Greek v1_197 = 94 ∧ verseTotal .Greek v1_197 = 9989 := ⟨rfl, rfl⟩

/-- Matthew 18:18 (Pym 99, 9877). -/
def v1_198 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega]
  ]
theorem v1_198_pair : verseCount .Greek v1_198 = 99 ∧ verseTotal .Greek v1_198 = 9877 := ⟨rfl, rfl⟩

/-- Matthew 18:19 (Pym 131, 17344). -/
def v1_199 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Gamma, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_199_pair : verseCount .Greek v1_199 = 131 ∧ verseTotal .Greek v1_199 = 17344 := ⟨rfl, rfl⟩

/-- Matthew 18:20 (Pym 62, 6519). -/
def v1_200 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Eta],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_200_pair : verseCount .Greek v1_200 = 62 ∧ verseTotal .Greek v1_200 = 6519 := ⟨rfl, rfl⟩

/-- Matthew 18:21 (Pym 89, 12593). -/
def v1_201 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Omicron, .Sigma, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal]
  ]
theorem v1_201_pair : verseCount .Greek v1_201 = 89 ∧ verseTotal .Greek v1_201 = 12593 := ⟨rfl, rfl⟩

/-- Matthew 18:22 (Pym 60, 7974). -/
def v1_202 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v1_202_pair : verseCount .Greek v1_202 = 60 ∧ verseTotal .Greek v1_202 = 7974 := ⟨rfl, rfl⟩

/-- Matthew 18:23 (Pym 88, 13469). -/
def v1_203 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omega, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Omicron, .SigmaFinal],
    [.Eta, .Theta, .Epsilon, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Rho, .Alpha, .Iota],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_203_pair : verseCount .Greek v1_203 = 88 ∧ verseTotal .Greek v1_203 = 13469 := ⟨rfl, rfl⟩

/-- Matthew 18:24 (Pym 65, 9639). -/
def v1_204 : VerseOf .Greek := [
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Eta, .SigmaFinal],
    [.Mu, .Upsilon, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Alpha, .Lambda, .Alpha, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_204_pair : verseCount .Greek v1_204 = 65 ∧ verseTotal .Greek v1_204 = 9639 := ⟨rfl, rfl⟩

/-- Matthew 18:25 (Pym 105, 9149). -/
def v1_205 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_205_pair : verseCount .Greek v1_205 = 105 ∧ verseTotal .Greek v1_205 = 9149 := ⟨rfl, rfl⟩

/-- Matthew 18:26 (Pym 70, 9744). -/
def v1_206 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_206_pair : verseCount .Greek v1_206 = 70 ∧ verseTotal .Greek v1_206 = 9744 := ⟨rfl, rfl⟩

/-- Matthew 18:27 (Pym 73, 8849). -/
def v1_207 : VerseOf .Greek := [
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Delta, .Alpha, .Nu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_207_pair : verseCount .Greek v1_207 = 73 ∧ verseTotal .Greek v1_207 = 8849 := ⟨rfl, rfl⟩

/-- Matthew 18:28 (Pym 120, 15257). -/
def v1_208 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Omega, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Nu, .Iota, .Gamma, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_208_pair : verseCount .Greek v1_208 = 120 ∧ verseTotal .Greek v1_208 = 15257 := ⟨rfl, rfl⟩

/-- Matthew 18:29 (Pym 73, 9765). -/
def v1_209 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Eta, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omega],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_209_pair : verseCount .Greek v1_209 = 73 ∧ verseTotal .Greek v1_209 = 9765 := ⟨rfl, rfl⟩

/-- Matthew 18:30 (Pym 67, 7551). -/
def v1_210 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Eta, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega],
    [.Tau, .Omicron],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_210_pair : verseCount .Greek v1_210 = 67 ∧ verseTotal .Greek v1_210 = 7551 := ⟨rfl, rfl⟩

/-- Matthew 18:31 (Pym 101, 12457). -/
def v1_211 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Sigma, .Alpha, .Phi, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v1_211_pair : verseCount .Greek v1_211 = 101 ∧ verseTotal .Greek v1_211 = 12457 := ⟨rfl, rfl⟩

/-- Matthew 18:32 (Pym 103, 10094). -/
def v1_212 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Epsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Epsilon],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .Nu],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon]
  ]
theorem v1_212_pair : verseCount .Greek v1_212 = 103 ∧ verseTotal .Greek v1_212 = 10094 := ⟨rfl, rfl⟩

/-- Matthew 18:33 (Pym 48, 5654). -/
def v1_213 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Sigma, .Epsilon],
    [.Eta, .Lambda, .Epsilon, .Eta, .Sigma, .Alpha]
  ]
theorem v1_213_pair : verseCount .Greek v1_213 = 48 ∧ verseTotal .Greek v1_213 = 5654 := ⟨rfl, rfl⟩

/-- Matthew 18:34 (Pym 79, 9951). -/
def v1_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Alpha, .Nu, .Iota, .Sigma, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_214_pair : verseCount .Greek v1_214 = 79 ∧ verseTotal .Greek v1_214 = 9951 := ⟨rfl, rfl⟩

/-- Matthew 18:35 (Pym 84, 13625). -/
def v1_215 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_215_pair : verseCount .Greek v1_215 = 84 ∧ verseTotal .Greek v1_215 = 13625 := ⟨rfl, rfl⟩

/-- Matthew 19:1 (Pym 111, 11083). -/
def v1_216 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Eta, .Rho, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Rho, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_216_pair : verseCount .Greek v1_216 = 111 ∧ verseTotal .Greek v1_216 = 11083 := ⟨rfl, rfl⟩

/-- Matthew 19:2 (Pym 53, 5770). -/
def v1_217 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_217_pair : verseCount .Greek v1_217 = 53 ∧ verseTotal .Greek v1_217 = 5770 := ⟨rfl, rfl⟩

/-- Matthew 19:3 (Pym 106, 11711). -/
def v1_218 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v1_218_pair : verseCount .Greek v1_218 = 106 ∧ verseTotal .Greek v1_218 = 11711 := ⟨rfl, rfl⟩

/-- Matthew 19:4 (Pym 72, 7242). -/
def v1_219 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Tau, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Rho, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Eta, .Lambda, .Upsilon],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_219_pair : verseCount .Greek v1_219 = 72 ∧ verseTotal .Greek v1_219 = 7242 := ⟨rfl, rfl⟩

/-- Matthew 19:5 (Pym 114, 10498). -/
def v1_220 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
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
theorem v1_220_pair : verseCount .Greek v1_220 = 114 ∧ verseTotal .Greek v1_220 = 10498 := ⟨rfl, rfl⟩

/-- Matthew 19:6 (Pym 66, 9439). -/
def v1_221 : VerseOf .Greek := [
    [.Omega, .Sigma, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Alpha, .Rho, .Xi],
    [.Mu, .Iota, .Alpha],
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Zeta, .Epsilon, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Chi, .Omega, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Omega]
  ]
theorem v1_221_pair : verseCount .Greek v1_221 = 66 ∧ verseTotal .Greek v1_221 = 9439 := ⟨rfl, rfl⟩

/-- Matthew 19:7 (Pym 72, 9146). -/
def v1_222 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_222_pair : verseCount .Greek v1_222 = 72 ∧ verseTotal .Greek v1_222 = 9146 := ⟨rfl, rfl⟩

/-- Matthew 19:8 (Pym 103, 14217). -/
def v1_223 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_223_pair : verseCount .Greek v1_223 = 103 ∧ verseTotal .Greek v1_223 = 14217 := ⟨rfl, rfl⟩

/-- Matthew 19:9 (Pym 104, 9107). -/
def v1_224 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Eta],
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota, .Chi, .Alpha, .Tau, .Alpha, .Iota]
  ]
theorem v1_224_pair : verseCount .Greek v1_224 = 104 ∧ verseTotal .Greek v1_224 = 9107 := ⟨rfl, rfl⟩

/-- Matthew 19:10 (Pym 82, 11279). -/
def v1_225 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Mu, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v1_225_pair : verseCount .Greek v1_225 = 82 ∧ verseTotal .Greek v1_225 = 11279 := ⟨rfl, rfl⟩

/-- Matthew 19:11 (Pym 56, 7064). -/
def v1_226 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omicron, .Tau, .Alpha, .Iota]
  ]
theorem v1_226_pair : verseCount .Greek v1_226 = 56 ∧ verseTotal .Greek v1_226 = 7064 := ⟨rfl, rfl⟩

/-- Matthew 19:12 (Pym 192, 28112). -/
def v1_227 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Kappa, .Omicron, .Iota, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Iota, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Omicron, .Iota],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Nu, .Omicron, .Upsilon, .Chi, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Epsilon, .Iota, .Nu],
    [.Chi, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Omega]
  ]
theorem v1_227_pair : verseCount .Greek v1_227 = 192 ∧ verseTotal .Greek v1_227 = 28112 := ⟨rfl, rfl⟩

/-- Matthew 19:13 (Pym 91, 9637). -/
def v1_228 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_228_pair : verseCount .Greek v1_228 = 91 ∧ verseTotal .Greek v1_228 = 9637 := ⟨rfl, rfl⟩

/-- Matthew 19:14 (Pym 93, 11987). -/
def v1_229 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v1_229_pair : verseCount .Greek v1_229 = 93 ∧ verseTotal .Greek v1_229 = 11987 := ⟨rfl, rfl⟩

/-- Matthew 19:15 (Pym 40, 3529). -/
def v1_230 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu]
  ]
theorem v1_230_pair : verseCount .Greek v1_230 = 40 ∧ verseTotal .Greek v1_230 = 3529 := ⟨rfl, rfl⟩

/-- Matthew 19:16 (Pym 68, 9129). -/
def v1_231 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Chi, .Omega],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v1_231_pair : verseCount .Greek v1_231 = 68 ∧ verseTotal .Greek v1_231 = 9129 := ⟨rfl, rfl⟩

/-- Matthew 19:17 (Pym 96, 10012). -/
def v1_232 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_232_pair : verseCount .Greek v1_232 = 96 ∧ verseTotal .Greek v1_232 = 10012 := ⟨rfl, rfl⟩

/-- Matthew 19:18 (Pym 80, 11775). -/
def v1_233 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Upsilon],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Iota, .Chi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Psi, .Epsilon, .Upsilon, .Delta, .Omicron, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_233_pair : verseCount .Greek v1_233 = 80 ∧ verseTotal .Greek v1_233 = 11775 := ⟨rfl, rfl⟩

/-- Matthew 19:19 (Pym 59, 6204). -/
def v1_234 : VerseOf .Greek := [
    [.Tau, .Iota, .Mu, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_234_pair : verseCount .Greek v1_234 = 59 ∧ verseTotal .Greek v1_234 = 6204 := ⟨rfl, rfl⟩

/-- Matthew 19:20 (Pym 47, 7091). -/
def v1_235 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha],
    [.Tau, .Iota],
    [.Epsilon, .Tau, .Iota],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omega]
  ]
theorem v1_235_pair : verseCount .Greek v1_235 = 47 ∧ verseTotal .Greek v1_235 = 7091 := ⟨rfl, rfl⟩

/-- Matthew 19:21 (Pym 119, 14057). -/
def v1_236 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Pi, .Omega, .Lambda, .Eta, .Sigma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Eta, .Sigma, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_236_pair : verseCount .Greek v1_236 = 119 ∧ verseTotal .Greek v1_236 = 14057 := ⟨rfl, rfl⟩

/-- Matthew 19:22 (Pym 65, 6246). -/
def v1_237 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Pi, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Kappa, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha]
  ]
theorem v1_237_pair : verseCount .Greek v1_237 = 65 ∧ verseTotal .Greek v1_237 = 6246 := ⟨rfl, rfl⟩

/-- Matthew 19:23 (Pym 99, 12712). -/
def v1_238 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Kappa, .Omicron, .Lambda, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu]
  ]
theorem v1_238_pair : verseCount .Greek v1_238 = 99 ∧ verseTotal .Greek v1_238 = 12712 := ⟨rfl, rfl⟩

/-- Matthew 19:24 (Pym 98, 9979). -/
def v1_239 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Upsilon, .Kappa, .Omicron, .Pi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Rho, .Upsilon, .Pi, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Rho, .Alpha, .Phi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Eta],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_239_pair : verseCount .Greek v1_239 = 98 ∧ verseTotal .Greek v1_239 = 9979 := ⟨rfl, rfl⟩

/-- Matthew 19:25 (Pym 67, 6777). -/
def v1_240 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v1_240_pair : verseCount .Greek v1_240 = 67 ∧ verseTotal .Greek v1_240 = 6777 := ⟨rfl, rfl⟩

/-- Matthew 19:26 (Pym 79, 9357). -/
def v1_241 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha]
  ]
theorem v1_241_pair : verseCount .Greek v1_241 = 79 ∧ verseTotal .Greek v1_241 = 9357 := ⟨rfl, rfl⟩

/-- Matthew 19:27 (Pym 85, 7718). -/
def v1_242 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_242_pair : verseCount .Greek v1_242 = 85 ∧ verseTotal .Greek v1_242 = 7718 := ⟨rfl, rfl⟩

/-- Matthew 19:28 (Pym 185, 20262). -/
def v1_243 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Alpha, .Lambda, .Iota, .Gamma, .Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Iota, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Theta, .Rho, .Omicron, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v1_243_pair : verseCount .Greek v1_243 = 185 ∧ verseTotal .Greek v1_243 = 20262 := ⟨rfl, rfl⟩

/-- Matthew 19:29 (Pym 145, 13567). -/
def v1_244 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .SigmaFinal],
    [.Eta],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Eta],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Pi, .Lambda, .Alpha, .Sigma, .Iota, .Omicron, .Nu, .Alpha],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_244_pair : verseCount .Greek v1_244 = 145 ∧ verseTotal .Greek v1_244 = 13567 := ⟨rfl, rfl⟩

/-- Matthew 19:30 (Pym 44, 6058). -/
def v1_245 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota]
  ]
theorem v1_245_pair : verseCount .Greek v1_245 = 44 ∧ verseTotal .Greek v1_245 = 6058 := ⟨rfl, rfl⟩

/-- Matthew 20:1 (Pym 106, 13307). -/
def v1_246 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Mu, .Alpha],
    [.Pi, .Rho, .Omega, .Iota],
    [.Mu, .Iota, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_246_pair : verseCount .Greek v1_246 = 106 ∧ verseTotal .Greek v1_246 = 13307 := ⟨rfl, rfl⟩

/-- Matthew 20:2 (Pym 80, 11263). -/
def v1_247 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_247_pair : verseCount .Greek v1_247 = 80 ∧ verseTotal .Greek v1_247 = 11263 := ⟨rfl, rfl⟩

/-- Matthew 20:3 (Pym 57, 6827). -/
def v1_248 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha],
    [.Alpha, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_248_pair : verseCount .Greek v1_248 = 57 ∧ verseTotal .Greek v1_248 = 6827 := ⟨rfl, rfl⟩

/-- Matthew 20:4 (Pym 68, 6307). -/
def v1_249 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Eta],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Nu],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_249_pair : verseCount .Greek v1_249 = 68 ∧ verseTotal .Greek v1_249 = 6307 := ⟨rfl, rfl⟩

/-- Matthew 20:5 (Pym 60, 6570). -/
def v1_250 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Kappa, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha, .Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_250_pair : verseCount .Greek v1_250 = 60 ∧ verseTotal .Greek v1_250 = 6570 := ⟨rfl, rfl⟩

/-- Matthew 20:6 (Pym 88, 8988). -/
def v1_251 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Omega, .Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Rho, .Gamma, .Omicron, .Iota]
  ]
theorem v1_251_pair : verseCount .Greek v1_251 = 88 ∧ verseTotal .Greek v1_251 = 8988 := ⟨rfl, rfl⟩

/-- Matthew 20:7 (Pym 75, 9378). -/
def v1_252 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Iota, .Sigma, .Theta, .Omega, .Sigma, .Alpha, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha]
  ]
theorem v1_252_pair : verseCount .Greek v1_252 = 75 ∧ verseTotal .Greek v1_252 = 9378 := ⟨rfl, rfl⟩

/-- Matthew 20:8 (Pym 131, 20367). -/
def v1_253 : VerseOf .Greek := [
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Omicron, .Pi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Iota, .Sigma, .Theta, .Omicron, .Nu],
    [.Alpha, .Rho, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu]
  ]
theorem v1_253_pair : verseCount .Greek v1_253 = 131 ∧ verseTotal .Greek v1_253 = 20367 := ⟨rfl, rfl⟩

/-- Matthew 20:9 (Pym 50, 3230). -/
def v1_254 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Alpha, .Nu, .Alpha],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v1_254_pair : verseCount .Greek v1_254 = 50 ∧ verseTotal .Greek v1_254 = 3230 := ⟨rfl, rfl⟩

/-- Matthew 20:10 (Pym 75, 6116). -/
def v1_255 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu, .Omicron, .Mu, .Iota, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Lambda, .Eta, .Mu, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Alpha],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota]
  ]
theorem v1_255_pair : verseCount .Greek v1_255 = 75 ∧ verseTotal .Greek v1_255 = 6116 := ⟨rfl, rfl⟩

/-- Matthew 20:11 (Pym 38, 3669). -/
def v1_256 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omicron, .Gamma, .Gamma, .Upsilon, .Zeta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_256_pair : verseCount .Greek v1_256 = 38 ∧ verseTotal .Greek v1_256 = 3669 := ⟨rfl, rfl⟩

/-- Matthew 20:12 (Pym 106, 12242). -/
def v1_257 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Sigma, .Omega, .Nu, .Alpha]
  ]
theorem v1_257_pair : verseCount .Greek v1_257 = 106 ∧ verseTotal .Greek v1_257 = 12242 := ⟨rfl, rfl⟩

/-- Matthew 20:13 (Pym 68, 8558). -/
def v1_258 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Tau, .Alpha, .Iota, .Rho, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega],
    [.Sigma, .Epsilon],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_258_pair : verseCount .Greek v1_258 = 68 ∧ verseTotal .Greek v1_258 = 8558 := ⟨rfl, rfl⟩

/-- Matthew 20:14 (Pym 50, 9006). -/
def v1_259 : VerseOf .Greek := [
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_259_pair : verseCount .Greek v1_259 = 50 ∧ verseTotal .Greek v1_259 = 9006 := ⟨rfl, rfl⟩

/-- Matthew 20:15 (Pym 77, 7841). -/
def v1_260 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Omicron],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_260_pair : verseCount .Greek v1_260 = 77 ∧ verseTotal .Greek v1_260 = 7841 := ⟨rfl, rfl⟩

/-- Matthew 20:16 (Pym 45, 7689). -/
def v1_261 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Omicron, .Iota]
  ]
theorem v1_261_pair : verseCount .Greek v1_261 = 45 ∧ verseTotal .Greek v1_261 = 7689 := ⟨rfl, rfl⟩

/-- Matthew 20:17 (Pym 87, 8527). -/
def v1_262 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_262_pair : verseCount .Greek v1_262 = 87 ∧ verseTotal .Greek v1_262 = 8527 := ⟨rfl, rfl⟩

/-- Matthew 20:18 (Pym 117, 12242). -/
def v1_263 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega]
  ]
theorem v1_263_pair : verseCount .Greek v1_263 = 117 ∧ verseTotal .Greek v1_263 = 12242 := ⟨rfl, rfl⟩

/-- Matthew 20:19 (Pym 95, 9965). -/
def v1_264 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Mu, .Pi, .Alpha, .Iota, .Xi, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_264_pair : verseCount .Greek v1_264 = 95 ∧ verseTotal .Greek v1_264 = 9965 := ⟨rfl, rfl⟩

/-- Matthew 20:20 (Pym 86, 14037). -/
def v1_265 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_265_pair : verseCount .Greek v1_265 = 86 ∧ verseTotal .Greek v1_265 = 14037 := ⟨rfl, rfl⟩

/-- Matthew 20:21 (Pym 110, 13583). -/
def v1_266 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_266_pair : verseCount .Greek v1_266 = 110 ∧ verseTotal .Greek v1_266 = 13583 := ⟨rfl, rfl⟩

/-- Matthew 20:22 (Pym 100, 10001). -/
def v1_267 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Sigma, .Theta, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Pi, .Iota, .Nu, .Epsilon, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v1_267_pair : verseCount .Greek v1_267 = 100 ∧ verseTotal .Greek v1_267 = 10001 := ⟨rfl, rfl⟩

/-- Matthew 20:23 (Pym 117, 13358). -/
def v1_268 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Iota, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Epsilon, .Upsilon, .Omega, .Nu, .Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Mu, .Omicron, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Iota, .SigmaFinal],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_268_pair : verseCount .Greek v1_268 = 117 ∧ verseTotal .Greek v1_268 = 13358 := ⟨rfl, rfl⟩

/-- Matthew 20:24 (Pym 47, 5239). -/
def v1_269 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Eta, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu]
  ]
theorem v1_269_pair : verseCount .Greek v1_269 = 47 ∧ verseTotal .Greek v1_269 = 5239 := ⟨rfl, rfl⟩

/-- Matthew 20:25 (Pym 115, 14963). -/
def v1_270 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Upsilon, .Rho, .Iota, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_270_pair : verseCount .Greek v1_270 = 115 ∧ verseTotal .Greek v1_270 = 14963 := ⟨rfl, rfl⟩

/-- Matthew 20:26 (Pym 66, 7663). -/
def v1_271 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_271_pair : verseCount .Greek v1_271 = 66 ∧ verseTotal .Greek v1_271 = 7663 := ⟨rfl, rfl⟩

/-- Matthew 20:27 (Pym 43, 5165). -/
def v1_272 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v1_272_pair : verseCount .Greek v1_272 = 43 ∧ verseTotal .Greek v1_272 = 5165 := ⟨rfl, rfl⟩

/-- Matthew 20:28 (Pym 93, 11708). -/
def v1_273 : VerseOf .Greek := [
    [.Omega, .Sigma, .Pi, .Epsilon, .Rho],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Upsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Alpha, .Nu, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu]
  ]
theorem v1_273_pair : verseCount .Greek v1_273 = 93 ∧ verseTotal .Greek v1_273 = 11708 := ⟨rfl, rfl⟩

/-- Matthew 20:29 (Pym 55, 9074). -/
def v1_274 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Iota, .Chi, .Omega],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal]
  ]
theorem v1_274_pair : verseCount .Greek v1_274 = 55 ∧ verseTotal .Greek v1_274 = 9074 := ⟨rfl, rfl⟩

/-- Matthew 20:30 (Pym 102, 9112). -/
def v1_275 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v1_275_pair : verseCount .Greek v1_275 = 102 ∧ verseTotal .Greek v1_275 = 9112 := ⟨rfl, rfl⟩

/-- Matthew 20:31 (Pym 87, 8574). -/
def v1_276 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Iota, .Omega, .Pi, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Sigma, .Omicron, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v1_276_pair : verseCount .Greek v1_276 = 87 ∧ verseTotal .Greek v1_276 = 8574 := ⟨rfl, rfl⟩

/-- Matthew 20:32 (Pym 54, 7192). -/
def v1_277 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_277_pair : verseCount .Greek v1_277 = 54 ∧ verseTotal .Greek v1_277 = 7192 := ⟨rfl, rfl⟩

/-- Matthew 20:33 (Pym 43, 5767). -/
def v1_278 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v1_278_pair : verseCount .Greek v1_278 = 43 ∧ verseTotal .Greek v1_278 = 5767 := ⟨rfl, rfl⟩

/-- Matthew 20:34 (Pym 78, 12138). -/
def v1_279 : VerseOf .Greek := [
    [.Sigma, .Pi, .Lambda, .Alpha, .Gamma, .Chi, .Nu, .Iota, .Sigma, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Mu, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_279_pair : verseCount .Greek v1_279 = 78 ∧ verseTotal .Greek v1_279 = 12138 := ⟨rfl, rfl⟩

/-- Matthew 21:1 (Pym 92, 9119). -/
def v1_280 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Phi, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v1_280_pair : verseCount .Greek v1_280 = 92 ∧ verseTotal .Greek v1_280 = 9119 := ⟨rfl, rfl⟩

/-- Matthew 21:2 (Pym 111, 13442). -/
def v1_281 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Nu, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_281_pair : verseCount .Greek v1_281 = 111 ∧ verseTotal .Greek v1_281 = 13442 := ⟨rfl, rfl⟩

/-- Matthew 21:3 (Pym 72, 9217). -/
def v1_282 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta],
    [.Tau, .Iota],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_282_pair : verseCount .Greek v1_282 = 72 ∧ verseTotal .Greek v1_282 = 9217 := ⟨rfl, rfl⟩

/-- Matthew 21:4 (Pym 53, 6014). -/
def v1_283 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_283_pair : verseCount .Greek v1_283 = 53 ∧ verseTotal .Greek v1_283 = 6014 := ⟨rfl, rfl⟩

/-- Matthew 21:5 (Pym 94, 11370). -/
def v1_284 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Rho, .Iota],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Rho, .Alpha, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Upsilon, .Pi, .Omicron, .Zeta, .Upsilon, .Gamma, .Iota, .Omicron, .Upsilon]
  ]
theorem v1_284_pair : verseCount .Greek v1_284 = 94 ∧ verseTotal .Greek v1_284 = 11370 := ⟨rfl, rfl⟩

/-- Matthew 21:6 (Pym 62, 6677). -/
def v1_285 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_285_pair : verseCount .Greek v1_285 = 62 ∧ verseTotal .Greek v1_285 = 6677 := ⟨rfl, rfl⟩

/-- Matthew 21:7 (Pym 73, 7625). -/
def v1_286 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_286_pair : verseCount .Greek v1_286 = 73 ∧ verseTotal .Greek v1_286 = 7625 := ⟨rfl, rfl⟩

/-- Matthew 21:8 (Pym 99, 14133). -/
def v1_287 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Omicron, .Pi, .Tau, .Omicron, .Nu],
    [.Kappa, .Lambda, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Nu, .Delta, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Rho, .Omega, .Nu, .Nu, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Delta, .Omega]
  ]
theorem v1_287_pair : verseCount .Greek v1_287 = 99 ∧ verseTotal .Greek v1_287 = 14133 := ⟨rfl, rfl⟩

/-- Matthew 21:9 (Pym 131, 16446). -/
def v1_288 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Psi, .Iota, .Sigma, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_288_pair : verseCount .Greek v1_288 = 131 ∧ verseTotal .Greek v1_288 = 16446 := ⟨rfl, rfl⟩

/-- Matthew 21:10 (Pym 69, 7233). -/
def v1_289 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Epsilon, .Iota, .Sigma, .Theta, .Eta],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Eta],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_289_pair : verseCount .Greek v1_289 = 69 ∧ verseTotal .Greek v1_289 = 7233 := ⟨rfl, rfl⟩

/-- Matthew 21:11 (Pym 63, 6049). -/
def v1_290 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Nu, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon, .Theta],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_290_pair : verseCount .Greek v1_290 = 63 ∧ verseTotal .Greek v1_290 = 6049 := ⟨rfl, rfl⟩

/-- Matthew 21:12 (Pym 157, 20760). -/
def v1_291 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Alpha, .Pi, .Epsilon, .Zeta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Omicron, .Lambda, .Lambda, .Upsilon, .Beta, .Iota, .Sigma, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omega, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v1_291_pair : verseCount .Greek v1_291 = 157 ∧ verseTotal .Greek v1_291 = 20760 := ⟨rfl, rfl⟩

/-- Matthew 21:13 (Pym 89, 8944). -/
def v1_292 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Eta, .Sigma, .Tau, .Omega, .Nu]
  ]
theorem v1_292_pair : verseCount .Greek v1_292 = 89 ∧ verseTotal .Greek v1_292 = 8944 := ⟨rfl, rfl⟩

/-- Matthew 21:14 (Pym 58, 9332). -/
def v1_293 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Omega, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_293_pair : verseCount .Greek v1_293 = 58 ∧ verseTotal .Greek v1_293 = 9332 := ⟨rfl, rfl⟩

/-- Matthew 21:15 (Pym 126, 14211). -/
def v1_294 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Iota, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Rho, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Eta, .Gamma, .Alpha, .Nu, .Alpha, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_294_pair : verseCount .Greek v1_294 = 126 ∧ verseTotal .Greek v1_294 = 14211 := ⟨rfl, rfl⟩

/-- Matthew 21:16 (Pym 119, 14382). -/
def v1_295 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Nu, .Eta, .Pi, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Eta, .Lambda, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Rho, .Tau, .Iota, .Sigma, .Omega],
    [.Alpha, .Iota, .Nu, .Omicron, .Nu]
  ]
theorem v1_295_pair : verseCount .Greek v1_295 = 119 ∧ verseTotal .Greek v1_295 = 14382 := ⟨rfl, rfl⟩

/-- Matthew 21:17 (Pym 62, 6501). -/
def v1_296 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Iota, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Upsilon, .Lambda, .Iota, .Sigma, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_296_pair : verseCount .Greek v1_296 = 62 ∧ verseTotal .Greek v1_296 = 6501 := ⟨rfl, rfl⟩

/-- Matthew 21:18 (Pym 34, 3208). -/
def v1_297 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Nu, .Alpha, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Nu, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_297_pair : verseCount .Greek v1_297 = 34 ∧ verseTotal .Greek v1_297 = 3208 := ⟨rfl, rfl⟩

/-- Matthew 21:19 (Pym 143, 13010). -/
def v1_298 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omega, .Nu],
    [.Sigma, .Upsilon, .Kappa, .Eta, .Nu],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Phi, .Upsilon, .Lambda, .Lambda, .Alpha],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Eta],
    [.Sigma, .Upsilon, .Kappa, .Eta]
  ]
theorem v1_298_pair : verseCount .Greek v1_298 = 143 ∧ verseTotal .Greek v1_298 = 13010 := ⟨rfl, rfl⟩

/-- Matthew 21:20 (Pym 61, 5377). -/
def v1_299 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Rho, .Eta, .Mu, .Alpha],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Eta],
    [.Sigma, .Upsilon, .Kappa, .Eta]
  ]
theorem v1_299_pair : verseCount .Greek v1_299 = 61 ∧ verseTotal .Greek v1_299 = 5377 := ⟨rfl, rfl⟩

/-- Matthew 21:21 (Pym 159, 15513). -/
def v1_300 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Kappa, .Rho, .Iota, .Theta, .Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Upsilon, .Kappa, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Alpha, .Rho, .Theta, .Eta, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Eta, .Theta, .Eta, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_300_pair : verseCount .Greek v1_300 = 159 ∧ verseTotal .Greek v1_300 = 15513 := ⟨rfl, rfl⟩

/-- Matthew 21:22 (Pym 52, 6060). -/
def v1_301 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Chi, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon]
  ]
theorem v1_301_pair : verseCount .Greek v1_301 = 52 ∧ verseTotal .Greek v1_301 = 6060 := ⟨rfl, rfl⟩

/-- Matthew 21:23 (Pym 147, 16228). -/
def v1_302 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_302_pair : verseCount .Greek v1_302 = 147 ∧ verseTotal .Greek v1_302 = 16228 := ⟨rfl, rfl⟩

/-- Matthew 21:24 (Pym 100, 12417). -/
def v1_303 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Nu, .Alpha],
    [.Omicron, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Eta, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega]
  ]
theorem v1_303_pair : verseCount .Greek v1_303 = 100 ∧ verseTotal .Greek v1_303 = 12417 := ⟨rfl, rfl⟩

/-- Matthew 21:25 (Pym 132, 15340). -/
def v1_304 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Eta, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Eta],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_304_pair : verseCount .Greek v1_304 = 132 ∧ verseTotal .Greek v1_304 = 15340 := ⟨rfl, rfl⟩

/-- Matthew 21:26 (Pym 75, 10927). -/
def v1_305 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .Nu]
  ]
theorem v1_305_pair : verseCount .Greek v1_305 = 75 ∧ verseTotal .Greek v1_305 = 10927 := ⟨rfl, rfl⟩

/-- Matthew 21:27 (Pym 91, 11530). -/
def v1_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Omega]
  ]
theorem v1_306_pair : verseCount .Greek v1_306 = 91 ∧ verseTotal .Greek v1_306 = 11530 := ⟨rfl, rfl⟩

/-- Matthew 21:28 (Pym 92, 12646). -/
def v1_307 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Delta, .Upsilon, .Omicron],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omega, .Tau, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Rho, .Gamma, .Alpha, .Zeta, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Iota]
  ]
theorem v1_307_pair : verseCount .Greek v1_307 = 92 ∧ verseTotal .Greek v1_307 = 12646 := ⟨rfl, rfl⟩

/-- Matthew 21:29 (Pym 52, 4018). -/
def v1_308 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_308_pair : verseCount .Greek v1_308 = 52 ∧ verseTotal .Greek v1_308 = 4018 := ⟨rfl, rfl⟩

/-- Matthew 21:30 (Pym 71, 9699). -/
def v1_309 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_309_pair : verseCount .Greek v1_309 = 71 ∧ verseTotal .Greek v1_309 = 9699 := ⟨rfl, rfl⟩

/-- Matthew 21:31 (Pym 140, 16158). -/
def v1_310 : VerseOf .Greek := [
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_310_pair : verseCount .Greek v1_310 = 140 ∧ verseTotal .Greek v1_310 = 16158 := ⟨rfl, rfl⟩

/-- Matthew 21:32 (Pym 149, 19375). -/
def v1_311 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Delta, .Omega],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Lambda, .Omega, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Mu, .Epsilon, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_311_pair : verseCount .Greek v1_311 = 149 ∧ verseTotal .Greek v1_311 = 19375 := ⟨rfl, rfl⟩

/-- Matthew 21:33 (Pym 165, 18238). -/
def v1_312 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Epsilon, .Sigma, .Pi, .Omicron, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Upsilon, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Rho, .Alpha, .Gamma, .Mu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Rho, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Eta, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omega, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Upsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Delta, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Delta, .Eta, .Mu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_312_pair : verseCount .Greek v1_312 = 165 ∧ verseTotal .Greek v1_312 = 18238 := ⟨rfl, rfl⟩

/-- Matthew 21:34 (Pym 92, 13447). -/
def v1_313 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Gamma, .Gamma, .Iota, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_313_pair : verseCount .Greek v1_313 = 92 ∧ verseTotal .Greek v1_313 = 13447 := ⟨rfl, rfl⟩

/-- Matthew 21:35 (Pym 78, 6730). -/
def v1_314 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Iota, .Theta, .Omicron, .Beta, .Omicron, .Lambda, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_314_pair : verseCount .Greek v1_314 = 78 ∧ verseTotal .Greek v1_314 = 6730 := ⟨rfl, rfl⟩

/-- Matthew 21:36 (Pym 69, 10625). -/
def v1_315 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omega, .Sigma, .Alpha, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v1_315_pair : verseCount .Greek v1_315 = 69 ∧ verseTotal .Greek v1_315 = 10625 := ⟨rfl, rfl⟩

/-- Matthew 21:37 (Pym 69, 9285). -/
def v1_316 : VerseOf .Greek := [
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Nu, .Tau, .Rho, .Alpha, .Pi, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_316_pair : verseCount .Greek v1_316 = 69 ∧ verseTotal .Greek v1_316 = 9285 := ⟨rfl, rfl⟩

/-- Matthew 21:38 (Pym 110, 12928). -/
def v1_317 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu, .Omicron, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_317_pair : verseCount .Greek v1_317 = 110 ∧ verseTotal .Greek v1_317 = 12928 := ⟨rfl, rfl⟩

/-- Matthew 21:39 (Pym 52, 5197). -/
def v1_318 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu]
  ]
theorem v1_318_pair : verseCount .Greek v1_318 = 52 ∧ verseTotal .Greek v1_318 = 5197 := ⟨rfl, rfl⟩

/-- Matthew 21:40 (Pym 59, 6743). -/
def v1_319 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_319_pair : verseCount .Greek v1_319 = 59 ∧ verseTotal .Greek v1_319 = 6743 := ⟨rfl, rfl⟩

/-- Matthew 21:41 (Pym 125, 18597). -/
def v1_320 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega, .Nu, .Alpha],
    [.Epsilon, .Kappa, .Delta, .Omega, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omega, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_320_pair : verseCount .Greek v1_320 = 125 ∧ verseTotal .Greek v1_320 = 18597 := ⟨rfl, rfl⟩

/-- Matthew 21:42 (Pym 161, 16469). -/
def v1_321 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Delta, .Omicron, .Kappa, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Eta, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu]
  ]
theorem v1_321_pair : verseCount .Greek v1_321 = 161 ∧ verseTotal .Greek v1_321 = 16469 := ⟨rfl, rfl⟩

/-- Matthew 21:43 (Pym 91, 11276). -/
def v1_322 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_322_pair : verseCount .Greek v1_322 = 91 ∧ verseTotal .Greek v1_322 = 11276 := ⟨rfl, rfl⟩

/-- Matthew 21:44 (Pym 64, 6650). -/
def v1_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Theta, .Lambda, .Alpha, .Sigma, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Phi],
    [.Omicron, .Nu],
    [.Delta],
    [.Alpha, .Nu],
    [.Pi, .Epsilon, .Sigma, .Eta],
    [.Lambda, .Iota, .Kappa, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_323_pair : verseCount .Greek v1_323 = 64 ∧ verseTotal .Greek v1_323 = 6650 := ⟨rfl, rfl⟩

/-- Matthew 21:45 (Pym 79, 8847). -/
def v1_324 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_324_pair : verseCount .Greek v1_324 = 79 ∧ verseTotal .Greek v1_324 = 8847 := ⟨rfl, rfl⟩

/-- Matthew 21:46 (Pym 70, 9012). -/
def v1_325 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu]
  ]
theorem v1_325_pair : verseCount .Greek v1_325 = 70 ∧ verseTotal .Greek v1_325 = 9012 := ⟨rfl, rfl⟩

/-- Matthew 22:1 (Pym 53, 4234). -/
def v1_326 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Beta, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v1_326_pair : verseCount .Greek v1_326 = 53 ∧ verseTotal .Greek v1_326 = 4234 := ⟨rfl, rfl⟩

/-- Matthew 22:2 (Pym 69, 12126). -/
def v1_327 : VerseOf .Greek := [
    [.Omega, .Mu, .Omicron, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_327_pair : verseCount .Greek v1_327 = 69 ∧ verseTotal .Greek v1_327 = 12126 := ⟨rfl, rfl⟩

/-- Matthew 22:3 (Pym 82, 8818). -/
def v1_328 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_328_pair : verseCount .Greek v1_328 = 82 ∧ verseTotal .Greek v1_328 = 8818 := ⟨rfl, rfl⟩

/-- Matthew 22:4 (Pym 141, 14770). -/
def v1_329 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Eta, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Kappa, .Alpha],
    [.Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Iota, .Tau, .Iota, .Sigma, .Tau, .Alpha],
    [.Tau, .Epsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_329_pair : verseCount .Greek v1_329 = 141 ∧ verseTotal .Greek v1_329 = 14770 := ⟨rfl, rfl⟩

/-- Matthew 22:5 (Pym 66, 4804). -/
def v1_330 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Mu, .Epsilon, .Lambda, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Alpha, .Gamma, .Rho, .Omicron, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Pi, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_330_pair : verseCount .Greek v1_330 = 66 ∧ verseTotal .Greek v1_330 = 4804 := ⟨rfl, rfl⟩

/-- Matthew 22:6 (Pym 57, 6175). -/
def v1_331 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Beta, .Rho, .Iota, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu]
  ]
theorem v1_331_pair : verseCount .Greek v1_331 = 57 ∧ verseTotal .Greek v1_331 = 6175 := ⟨rfl, rfl⟩

/-- Matthew 22:7 (Pym 96, 12653). -/
def v1_332 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omega, .Rho, .Gamma, .Iota, .Sigma, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Alpha],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Pi, .Rho, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_332_pair : verseCount .Greek v1_332 = 96 ∧ verseTotal .Greek v1_332 = 12653 := ⟨rfl, rfl⟩

/-- Matthew 22:8 (Pym 72, 6249). -/
def v1_333 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Iota]
  ]
theorem v1_333_pair : verseCount .Greek v1_333 = 72 ∧ verseTotal .Greek v1_333 = 6249 := ⟨rfl, rfl⟩

/-- Matthew 22:9 (Pym 72, 9193). -/
def v1_334 : VerseOf .Greek := [
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Xi, .Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_334_pair : verseCount .Greek v1_334 = 72 ∧ verseTotal .Greek v1_334 = 9193 := ⟨rfl, rfl⟩

/-- Matthew 22:10 (Pym 109, 9556). -/
def v1_335 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Gamma, .Alpha, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v1_335_pair : verseCount .Greek v1_335 = 109 ∧ verseTotal .Greek v1_335 = 9556 := ⟨rfl, rfl⟩

/-- Matthew 22:11 (Pym 86, 7755). -/
def v1_336 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Nu, .Delta, .Epsilon, .Delta, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_336_pair : verseCount .Greek v1_336 = 86 ∧ verseTotal .Greek v1_336 = 7755 := ⟨rfl, rfl⟩

/-- Matthew 22:12 (Pym 59, 8330). -/
def v1_337 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Tau, .Alpha, .Iota, .Rho, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Nu, .Delta, .Upsilon, .Mu, .Alpha],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Iota, .Mu, .Omega, .Theta, .Eta]
  ]
theorem v1_337_pair : verseCount .Greek v1_337 = 59 ∧ verseTotal .Greek v1_337 = 8330 := ⟨rfl, rfl⟩

/-- Matthew 22:13 (Pym 131, 15199). -/
def v1_338 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Theta, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Upsilon, .Gamma, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_338_pair : verseCount .Greek v1_338 = 131 ∧ verseTotal .Greek v1_338 = 15199 := ⟨rfl, rfl⟩

/-- Matthew 22:14 (Pym 36, 1769). -/
def v1_339 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Lambda, .Eta, .Tau, .Omicron, .Iota],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Lambda, .Epsilon, .Kappa, .Tau, .Omicron, .Iota]
  ]
theorem v1_339_pair : verseCount .Greek v1_339 = 36 ∧ verseTotal .Greek v1_339 = 1769 := ⟨rfl, rfl⟩

/-- Matthew 22:15 (Pym 69, 9003). -/
def v1_340 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Gamma, .Iota, .Delta, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega]
  ]
theorem v1_340_pair : verseCount .Greek v1_340 = 69 ∧ verseTotal .Greek v1_340 = 9003 := ⟨rfl, rfl⟩

/-- Matthew 22:16 (Pym 177, 19882). -/
def v1_341 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Eta, .Rho, .Omega, .Delta, .Iota, .Alpha, .Nu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu]
  ]
theorem v1_341_pair : verseCount .Greek v1_341 = 177 ∧ verseTotal .Greek v1_341 = 19882 := ⟨rfl, rfl⟩

/-- Matthew 22:17 (Pym 51, 3925). -/
def v1_342 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Upsilon, .Nu, .Alpha, .Iota],
    [.Kappa, .Eta, .Nu, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Eta],
    [.Omicron, .Upsilon]
  ]
theorem v1_342_pair : verseCount .Greek v1_342 = 51 ∧ verseTotal .Greek v1_342 = 3925 := ⟨rfl, rfl⟩

/-- Matthew 22:18 (Pym 57, 5977). -/
def v1_343 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Iota, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v1_343_pair : verseCount .Greek v1_343 = 57 ∧ verseTotal .Greek v1_343 = 5977 := ⟨rfl, rfl⟩

/-- Matthew 22:19 (Pym 58, 5369). -/
def v1_344 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Omicron],
    [.Nu, .Omicron, .Mu, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Eta, .Nu, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v1_344_pair : verseCount .Greek v1_344 = 58 ∧ verseTotal .Greek v1_344 = 5369 := ⟨rfl, rfl⟩

/-- Matthew 22:20 (Pym 41, 4043). -/
def v1_345 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Eta],
    [.Epsilon, .Iota, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Rho, .Alpha, .Phi, .Eta]
  ]
theorem v1_345_pair : verseCount .Greek v1_345 = 41 ∧ verseTotal .Greek v1_345 = 4043 := ⟨rfl, rfl⟩

/-- Matthew 22:21 (Pym 79, 10375). -/
def v1_346 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Delta, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v1_346_pair : verseCount .Greek v1_346 = 79 ∧ verseTotal .Greek v1_346 = 10375 := ⟨rfl, rfl⟩

/-- Matthew 22:22 (Pym 44, 4077). -/
def v1_347 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Alpha, .Nu]
  ]
theorem v1_347_pair : verseCount .Greek v1_347 = 44 ∧ verseTotal .Greek v1_347 = 4077 := ⟨rfl, rfl⟩

/-- Matthew 22:23 (Pym 81, 7527). -/
def v1_348 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_348_pair : verseCount .Greek v1_348 = 81 ∧ verseTotal .Greek v1_348 = 7527 := ⟨rfl, rfl⟩

/-- Matthew 22:24 (Pym 124, 15169). -/
def v1_349 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Alpha, .Mu, .Beta, .Rho, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_349_pair : verseCount .Greek v1_349 = 124 ∧ verseTotal .Greek v1_349 = 15169 := ⟨rfl, rfl⟩

/-- Matthew 22:25 (Pym 99, 12943). -/
def v1_350 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Sigma, .Pi, .Epsilon, .Rho, .Mu, .Alpha],
    [.Alpha, .Phi, .Eta, .Kappa, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_350_pair : verseCount .Greek v1_350 = 99 ∧ verseTotal .Greek v1_350 = 12943 := ⟨rfl, rfl⟩

/-- Matthew 22:26 (Pym 38, 5997). -/
def v1_351 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha]
  ]
theorem v1_351_pair : verseCount .Greek v1_351 = 38 ∧ verseTotal .Greek v1_351 = 5997 := ⟨rfl, rfl⟩

/-- Matthew 22:27 (Pym 28, 3085). -/
def v1_352 : VerseOf .Greek := [
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta]
  ]
theorem v1_352_pair : verseCount .Greek v1_352 = 28 ∧ verseTotal .Greek v1_352 = 3085 := ⟨rfl, rfl⟩

/-- Matthew 22:28 (Pym 56, 7218). -/
def v1_353 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Chi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_353_pair : verseCount .Greek v1_353 = 56 ∧ verseTotal .Greek v1_353 = 7218 := ⟨rfl, rfl⟩

/-- Matthew 22:29 (Pym 77, 7151). -/
def v1_354 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Gamma, .Rho, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_354_pair : verseCount .Greek v1_354 = 77 ∧ verseTotal .Greek v1_354 = 7151 := ⟨rfl, rfl⟩

/-- Matthew 22:30 (Pym 73, 8569). -/
def v1_355 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Alpha, .Mu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omega, .SigmaFinal],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Iota],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_355_pair : verseCount .Greek v1_355 = 73 ∧ verseTotal .Greek v1_355 = 8569 := ⟨rfl, rfl⟩

/-- Matthew 22:31 (Pym 68, 9923). -/
def v1_356 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Rho, .Eta, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_356_pair : verseCount .Greek v1_356 = 68 ∧ verseTotal .Greek v1_356 = 9923 := ⟨rfl, rfl⟩

/-- Matthew 22:32 (Pym 73, 7710). -/
def v1_357 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Alpha, .Beta, .Rho, .Alpha, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Alpha, .Alpha, .Kappa],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Iota, .Alpha, .Kappa, .Omega, .Beta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Zeta, .Omega, .Nu, .Tau, .Omega, .Nu]
  ]
theorem v1_357_pair : verseCount .Greek v1_357 = 73 ∧ verseTotal .Greek v1_357 = 7710 := ⟨rfl, rfl⟩

/-- Matthew 22:33 (Pym 48, 5417). -/
def v1_358 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Pi, .Lambda, .Eta, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_358_pair : verseCount .Greek v1_358 = 48 ∧ verseTotal .Greek v1_358 = 5417 := ⟨rfl, rfl⟩

/-- Matthew 22:34 (Pym 69, 9340). -/
def v1_359 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Phi, .Iota, .Mu, .Omega, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_359_pair : verseCount .Greek v1_359 = 69 ∧ verseTotal .Greek v1_359 = 9340 := ⟨rfl, rfl⟩

/-- Matthew 22:35 (Pym 43, 5752). -/
def v1_360 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Nu, .Omicron, .Mu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Rho, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_360_pair : verseCount .Greek v1_360 = 43 ∧ verseTotal .Greek v1_360 = 5752 := ⟨rfl, rfl⟩

/-- Matthew 22:36 (Pym 33, 3101). -/
def v1_361 : VerseOf .Greek := [
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon],
    [.Pi, .Omicron, .Iota, .Alpha],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega]
  ]
theorem v1_361_pair : verseCount .Greek v1_361 = 33 ∧ verseTotal .Greek v1_361 = 3101 := ⟨rfl, rfl⟩

/-- Matthew 22:37 (Pym 88, 9950). -/
def v1_362 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Delta, .Iota, .Alpha, .Nu, .Omicron, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_362_pair : verseCount .Greek v1_362 = 88 ∧ verseTotal .Greek v1_362 = 9950 := ⟨rfl, rfl⟩

/-- Matthew 22:38 (Pym 30, 3151). -/
def v1_363 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta]
  ]
theorem v1_363_pair : verseCount .Greek v1_363 = 30 ∧ verseTotal .Greek v1_363 = 3151 := ⟨rfl, rfl⟩

/-- Matthew 22:39 (Pym 49, 5796). -/
def v1_364 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_364_pair : verseCount .Greek v1_364 = 49 ∧ verseTotal .Greek v1_364 = 5796 := ⟨rfl, rfl⟩

/-- Matthew 22:40 (Pym 57, 5635). -/
def v1_365 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Nu, .Omicron, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_365_pair : verseCount .Greek v1_365 = 57 ∧ verseTotal .Greek v1_365 = 5635 := ⟨rfl, rfl⟩

/-- Matthew 22:41 (Pym 47, 8322). -/
def v1_366 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_366_pair : verseCount .Greek v1_366 = 47 ∧ verseTotal .Greek v1_366 = 8322 := ⟨rfl, rfl⟩

/-- Matthew 22:42 (Pym 64, 9785). -/
def v1_367 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta]
  ]
theorem v1_367_pair : verseCount .Greek v1_367 = 64 ∧ verseTotal .Greek v1_367 = 9785 := ⟨rfl, rfl⟩

/-- Matthew 22:43 (Pym 53, 6419). -/
def v1_368 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Epsilon, .Nu],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu]
  ]
theorem v1_368_pair : verseCount .Greek v1_368 = 53 ∧ verseTotal .Greek v1_368 = 6419 := ⟨rfl, rfl⟩

/-- Matthew 22:44 (Pym 76, 15238). -/
def v1_369 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omicron, .Upsilon],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Xi, .Iota, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu],
    [.Theta, .Omega],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Chi, .Theta, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Alpha, .Tau, .Omega],
    [.Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Delta, .Omega, .Nu],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_369_pair : verseCount .Greek v1_369 = 76 ∧ verseTotal .Greek v1_369 = 15238 := ⟨rfl, rfl⟩

/-- Matthew 22:45 (Pym 43, 5987). -/
def v1_370 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Alpha, .Upsilon, .Iota, .Delta],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Omega, .SigmaFinal],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_370_pair : verseCount .Greek v1_370 = 43 ∧ verseTotal .Greek v1_370 = 5987 := ⟨rfl, rfl⟩

/-- Matthew 22:46 (Pym 91, 9706). -/
def v1_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Pi],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota]
  ]
theorem v1_371_pair : verseCount .Greek v1_371 = 91 ∧ verseTotal .Greek v1_371 = 9706 := ⟨rfl, rfl⟩

/-- Matthew 23:1 (Pym 49, 5873). -/
def v1_372 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Chi, .Lambda, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_372_pair : verseCount .Greek v1_372 = 49 ∧ verseTotal .Greek v1_372 = 5873 := ⟨rfl, rfl⟩

/-- Matthew 23:2 (Pym 60, 6365). -/
def v1_373 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v1_373_pair : verseCount .Greek v1_373 = 60 ∧ verseTotal .Greek v1_373 = 6365 := ⟨rfl, rfl⟩

/-- Matthew 23:3 (Pym 93, 9450). -/
def v1_374 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_374_pair : verseCount .Greek v1_374 = 93 ∧ verseTotal .Greek v1_374 = 9450 := ⟨rfl, rfl⟩

/-- Matthew 23:4 (Pym 103, 16050). -/
def v1_375 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Sigma, .Mu, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Alpha],
    [.Beta, .Alpha, .Rho, .Epsilon, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Iota, .Theta, .Epsilon, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omega, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Iota, .Nu, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_375_pair : verseCount .Greek v1_375 = 103 ∧ verseTotal .Greek v1_375 = 16050 := ⟨rfl, rfl⟩

/-- Matthew 23:5 (Pym 107, 12924). -/
def v1_376 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Alpha, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Lambda, .Alpha, .Tau, .Upsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Tau, .Eta, .Rho, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Upsilon, .Nu, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Rho, .Alpha, .Sigma, .Pi, .Epsilon, .Delta, .Alpha]
  ]
theorem v1_376_pair : verseCount .Greek v1_376 = 107 ∧ verseTotal .Greek v1_376 = 12924 := ⟨rfl, rfl⟩

/-- Matthew 23:6 (Pym 74, 8788). -/
def v1_377 : VerseOf .Greek := [
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Lambda, .Iota, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Kappa, .Alpha, .Theta, .Epsilon, .Delta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal]
  ]
theorem v1_377_pair : verseCount .Greek v1_377 = 74 ∧ verseTotal .Greek v1_377 = 8788 := ⟨rfl, rfl⟩

/-- Matthew 23:7 (Pym 60, 7166). -/
def v1_378 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Rho, .Alpha, .Beta, .Beta, .Iota]
  ]
theorem v1_378_pair : verseCount .Greek v1_378 = 60 ∧ verseTotal .Greek v1_378 = 7166 := ⟨rfl, rfl⟩

/-- Matthew 23:8 (Pym 71, 6421). -/
def v1_379 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_379_pair : verseCount .Greek v1_379 = 71 ∧ verseTotal .Greek v1_379 = 6421 := ⟨rfl, rfl⟩

/-- Matthew 23:9 (Pym 62, 6943). -/
def v1_380 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v1_380_pair : verseCount .Greek v1_380 = 62 ∧ verseTotal .Greek v1_380 = 6943 := ⟨rfl, rfl⟩

/-- Matthew 23:10 (Pym 52, 5354). -/
def v1_381 : VerseOf .Greek := [
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Kappa, .Lambda, .Eta, .Theta, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Eta, .Gamma, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Gamma, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_381_pair : verseCount .Greek v1_381 = 52 ∧ verseTotal .Greek v1_381 = 5354 := ⟨rfl, rfl⟩

/-- Matthew 23:11 (Pym 30, 4512). -/
def v1_382 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_382_pair : verseCount .Greek v1_382 = 30 ∧ verseTotal .Greek v1_382 = 4512 := ⟨rfl, rfl⟩

/-- Matthew 23:12 (Pym 67, 11040). -/
def v1_383 : VerseOf .Greek := [
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Psi, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Sigma, .Tau, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .Pi, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_383_pair : verseCount .Greek v1_383 = 67 ∧ verseTotal .Greek v1_383 = 11040 := ⟨rfl, rfl⟩

/-- Matthew 23:13 (Pym 150, 17993). -/
def v1_384 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega, .Nu],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Iota, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_384_pair : verseCount .Greek v1_384 = 150 ∧ verseTotal .Greek v1_384 = 17993 := ⟨rfl, rfl⟩

/-- Matthew 23:15 (Pym 144, 12685). -/
def v1_385 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Alpha, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Xi, .Eta, .Rho, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Epsilon, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Pi, .Lambda, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_385_pair : verseCount .Greek v1_385 = 144 ∧ verseTotal .Greek v1_385 = 12685 := ⟨rfl, rfl⟩

/-- Matthew 23:16 (Pym 89, 12897). -/
def v1_386 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Delta, .Eta, .Gamma, .Omicron, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota]
  ]
theorem v1_386_pair : verseCount .Greek v1_386 = 89 ∧ verseTotal .Greek v1_386 = 12897 := ⟨rfl, rfl⟩

/-- Matthew 23:17 (Pym 61, 8817). -/
def v1_387 : VerseOf .Greek := [
    [.Mu, .Omega, .Rho, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .SigmaFinal],
    [.Eta],
    [.Omicron],
    [.Nu, .Alpha, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Rho, .Upsilon, .Sigma, .Omicron, .Nu]
  ]
theorem v1_387_pair : verseCount .Greek v1_387 = 61 ∧ verseTotal .Greek v1_387 = 8817 := ⟨rfl, rfl⟩

/-- Matthew 23:18 (Pym 74, 12436). -/
def v1_388 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .SigmaFinal],
    [.Delta],
    [.Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Sigma, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Omega, .Rho, .Omega],
    [.Tau, .Omega],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota]
  ]
theorem v1_388_pair : verseCount .Greek v1_388 = 74 ∧ verseTotal .Greek v1_388 = 12436 := ⟨rfl, rfl⟩

/-- Matthew 23:19 (Pym 55, 6942). -/
def v1_389 : VerseOf .Greek := [
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu],
    [.Eta],
    [.Tau, .Omicron],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Rho, .Omicron, .Nu]
  ]
theorem v1_389_pair : verseCount .Greek v1_389 = 55 ∧ verseTotal .Greek v1_389 = 6942 := ⟨rfl, rfl⟩

/-- Matthew 23:20 (Pym 60, 9559). -/
def v1_390 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Mu, .Omicron, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Upsilon, .Sigma, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Rho, .Iota, .Omega],
    [.Omicron, .Mu, .Nu, .Upsilon, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_390_pair : verseCount .Greek v1_390 = 60 ∧ verseTotal .Greek v1_390 = 9559 := ⟨rfl, rfl⟩

/-- Matthew 23:21 (Pym 52, 8077). -/
def v1_391 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Mu, .Omicron, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Omega],
    [.Omicron, .Mu, .Nu, .Upsilon, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_391_pair : verseCount .Greek v1_391 = 52 ∧ verseTotal .Greek v1_391 = 8077 := ⟨rfl, rfl⟩

/-- Matthew 23:22 (Pym 67, 11497). -/
def v1_392 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Omicron, .Mu, .Omicron, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omega],
    [.Omicron, .Mu, .Nu, .Upsilon, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Rho, .Omicron, .Nu, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omega],
    [.Epsilon, .Pi, .Alpha, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_392_pair : verseCount .Greek v1_392 = 67 ∧ verseTotal .Greek v1_392 = 11497 := ⟨rfl, rfl⟩

/-- Matthew 23:23 (Pym 178, 16194). -/
def v1_393 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Upsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Eta, .Delta, .Upsilon, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Nu, .Eta, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Kappa, .Upsilon, .Mu, .Iota, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Rho, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Lambda, .Epsilon, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Phi, .Iota, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v1_393_pair : verseCount .Greek v1_393 = 178 ∧ verseTotal .Greek v1_393 = 16194 := ⟨rfl, rfl⟩

/-- Matthew 23:24 (Pym 58, 6485). -/
def v1_394 : VerseOf .Greek := [
    [.Omicron, .Delta, .Eta, .Gamma, .Omicron, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Delta, .Iota, .Upsilon, .Lambda, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omega, .Nu, .Omega, .Pi, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Mu, .Eta, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Iota, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_394_pair : verseCount .Greek v1_394 = 58 ∧ verseTotal .Greek v1_394 = 6485 := ⟨rfl, rfl⟩

/-- Matthew 23:25 (Pym 122, 12202). -/
def v1_395 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Psi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Rho, .Pi, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Rho, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_395_pair : verseCount .Greek v1_395 = 122 ∧ verseTotal .Greek v1_395 = 12202 := ⟨rfl, rfl⟩

/-- Matthew 23:26 (Pym 93, 11356). -/
def v1_396 : VerseOf .Greek := [
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Epsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Epsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Iota, .Sigma, .Omicron, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Omicron, .Psi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Nu]
  ]
theorem v1_396_pair : verseCount .Greek v1_396 = 93 ∧ verseTotal .Greek v1_396 = 11356 := ⟨rfl, rfl⟩

/-- Matthew 23:27 (Pym 150, 15327). -/
def v1_397 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Mu, .Omicron, .Iota, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha, .Phi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Phi, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Mu, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Sigma, .Tau, .Epsilon, .Omega, .Nu],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Kappa, .Alpha, .Theta, .Alpha, .Rho, .Sigma, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_397_pair : verseCount .Greek v1_397 = 150 ∧ verseTotal .Greek v1_397 = 15327 := ⟨rfl, rfl⟩

/-- Matthew 23:28 (Pym 88, 10786). -/
def v1_398 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Omega, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Phi, .Alpha, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Omicron, .Mu, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_398_pair : verseCount .Greek v1_398 = 88 ∧ verseTotal .Greek v1_398 = 10786 := ⟨rfl, rfl⟩

/-- Matthew 23:29 (Pym 104, 13269). -/
def v1_399 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Upsilon, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Kappa, .Omicron, .Delta, .Omicron, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Alpha, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Sigma, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_399_pair : verseCount .Greek v1_399 = 104 ∧ verseTotal .Greek v1_399 = 13269 := ⟨rfl, rfl⟩
