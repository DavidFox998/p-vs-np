/-!
# The Tapestry — NT 04-Jn, part 3 of 3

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


/-- John 19:33 (Pym 68, 7317). -/
def v2_0 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Eta, .Delta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Omicron, .Tau, .Alpha],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Alpha, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Lambda, .Eta]
  ]
theorem v2_0_pair : verseCount .Greek v2_0 = 68 ∧ verseTotal .Greek v2_0 = 7317 := ⟨rfl, rfl⟩

/-- John 19:34 (Pym 71, 10362). -/
def v2_1 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Chi, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Nu, .Upsilon, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Alpha, .Iota, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho]
  ]
theorem v2_1_pair : verseCount .Greek v2_1 = 71 ∧ verseTotal .Greek v2_1 = 10362 := ⟨rfl, rfl⟩

/-- John 19:35 (Pym 100, 9013). -/
def v2_2 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon]
  ]
theorem v2_2_pair : verseCount .Greek v2_2 = 100 ∧ verseTotal .Greek v2_2 = 9013 := ⟨rfl, rfl⟩

/-- John 19:36 (Pym 57, 7577). -/
def v2_3 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron, .Sigma, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Tau, .Rho, .Iota, .Beta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_3_pair : verseCount .Greek v2_3 = 57 ∧ verseTotal .Greek v2_3 = 7577 := ⟨rfl, rfl⟩

/-- John 19:37 (Pym 46, 3518). -/
def v2_4 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Psi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Kappa, .Epsilon, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v2_4_pair : verseCount .Greek v2_4 = 46 ∧ verseTotal .Greek v2_4 = 3518 := ⟨rfl, rfl⟩

/-- John 19:38 (Pym 165, 21765). -/
def v2_5 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu],
    [.Iota, .Omega, .Sigma, .Eta, .Phi],
    [.Alpha, .Pi, .Omicron],
    [.Alpha, .Rho, .Iota, .Mu, .Alpha, .Theta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Upsilon, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Eta],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_5_pair : verseCount .Greek v2_5 = 165 ∧ verseTotal .Greek v2_5 = 21765 := ⟨rfl, rfl⟩

/-- John 19:39 (Pym 87, 10633). -/
def v2_6 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Iota, .Kappa, .Omicron, .Delta, .Eta, .Mu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Omega, .Nu],
    [.Mu, .Iota, .Gamma, .Mu, .Alpha],
    [.Sigma, .Mu, .Upsilon, .Rho, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Omicron, .Eta, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Lambda, .Iota, .Tau, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu]
  ]
theorem v2_6_pair : verseCount .Greek v2_6 = 87 ∧ verseTotal .Greek v2_6 = 10633 := ⟨rfl, rfl⟩

/-- John 19:40 (Pym 97, 12867). -/
def v2_7 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Theta, .Omicron, .Nu, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Alpha, .Phi, .Iota, .Alpha, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v2_7_pair : verseCount .Greek v2_7 = 97 ∧ verseTotal .Greek v2_7 = 12867 := ⟨rfl, rfl⟩

/-- John 19:41 (Pym 82, 11516). -/
def v2_8 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Kappa, .Eta, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Eta, .Pi, .Omega],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_8_pair : verseCount .Greek v2_8 = 82 ∧ verseTotal .Greek v2_8 = 11516 := ⟨rfl, rfl⟩

/-- John 19:42 (Pym 69, 7236). -/
def v2_9 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_9_pair : verseCount .Greek v2_9 = 69 ∧ verseTotal .Greek v2_9 = 7236 := ⟨rfl, rfl⟩

/-- John 20:1 (Pym 109, 10535). -/
def v2_10 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Mu, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omega, .Iota],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Eta, .Rho, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_10_pair : verseCount .Greek v2_10 = 109 ∧ verseTotal .Greek v2_10 = 10535 := ⟨rfl, rfl⟩

/-- John 20:2 (Pym 139, 13761). -/
def v2_11 : VerseOf .Greek := [
    [.Tau, .Rho, .Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .Nu],
    [.Omicron, .Nu],
    [.Epsilon, .Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_11_pair : verseCount .Greek v2_11 = 139 ∧ verseTotal .Greek v2_11 = 13761 := ⟨rfl, rfl⟩

/-- John 20:3 (Pym 56, 4597). -/
def v2_12 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v2_12_pair : verseCount .Greek v2_12 = 56 ∧ verseTotal .Greek v2_12 = 4597 := ⟨rfl, rfl⟩

/-- John 20:4 (Pym 86, 9023). -/
def v2_13 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Rho, .Epsilon, .Chi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Omicron, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Epsilon, .Delta, .Rho, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v2_13_pair : verseCount .Greek v2_13 = 86 ∧ verseTotal .Greek v2_13 = 9023 := ⟨rfl, rfl⟩

/-- John 20:5 (Pym 49, 3570). -/
def v2_14 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Upsilon, .Psi, .Alpha, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Alpha],
    [.Omicron, .Theta, .Omicron, .Nu, .Iota, .Alpha],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v2_14_pair : verseCount .Greek v2_14 = 49 ∧ verseTotal .Greek v2_14 = 3570 := ⟨rfl, rfl⟩

/-- John 20:6 (Pym 85, 9186). -/
def v2_15 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Omicron, .Theta, .Omicron, .Nu, .Iota, .Alpha],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Alpha]
  ]
theorem v2_15_pair : verseCount .Greek v2_15 = 85 ∧ verseTotal .Greek v2_15 = 9186 := ⟨rfl, rfl⟩

/-- John 20:7 (Pym 93, 11178). -/
def v2_16 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Omicron, .Upsilon, .Delta, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Eta, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Theta, .Omicron, .Nu, .Iota, .Omega, .Nu],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Tau, .Upsilon, .Lambda, .Iota, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu]
  ]
theorem v2_16_pair : verseCount .Greek v2_16 = 93 ∧ verseTotal .Greek v2_16 = 11178 := ⟨rfl, rfl⟩

/-- John 20:8 (Pym 77, 7273). -/
def v2_17 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_17_pair : verseCount .Greek v2_17 = 77 ∧ verseTotal .Greek v2_17 = 7273 := ⟨rfl, rfl⟩

/-- John 20:9 (Pym 53, 5652). -/
def v2_18 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_18_pair : verseCount .Greek v2_18 = 53 ∧ verseTotal .Greek v2_18 = 5652 := ⟨rfl, rfl⟩

/-- John 20:10 (Pym 34, 3209). -/
def v2_19 : VerseOf .Greek := [
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v2_19_pair : verseCount .Greek v2_19 = 34 ∧ verseTotal .Greek v2_19 = 3209 := ⟨rfl, rfl⟩

/-- John 20:11 (Pym 73, 8679). -/
def v2_20 : VerseOf .Greek := [
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega],
    [.Epsilon, .Xi, .Omega],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Upsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v2_20_pair : verseCount .Greek v2_20 = 73 ∧ verseTotal .Greek v2_20 = 8679 := ⟨rfl, rfl⟩

/-- John 20:12 (Pym 99, 10617). -/
def v2_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Delta, .Upsilon, .Omicron],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Lambda, .Epsilon, .Upsilon, .Kappa, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Sigma, .Iota, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Mu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v2_21_pair : verseCount .Greek v2_21 = 99 ∧ verseTotal .Greek v2_21 = 10617 := ⟨rfl, rfl⟩

/-- John 20:13 (Pym 90, 7951). -/
def v2_22 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_22_pair : verseCount .Greek v2_22 = 90 ∧ verseTotal .Greek v2_22 = 7951 := ⟨rfl, rfl⟩

/-- John 20:14 (Pym 77, 10663). -/
def v2_23 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_23_pair : verseCount .Greek v2_23 = 77 ∧ verseTotal .Greek v2_23 = 10663 := ⟨rfl, rfl⟩

/-- John 20:15 (Pym 134, 15232). -/
def v2_24 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Kappa, .Lambda, .Alpha, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Eta, .Pi, .Omicron, .Upsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Omega]
  ]
theorem v2_24_pair : verseCount .Greek v2_24 = 134 ∧ verseTotal .Greek v2_24 = 15232 := ⟨rfl, rfl⟩

/-- John 20:16 (Pym 78, 6773). -/
def v2_25 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Rho, .Alpha, .Beta, .Beta, .Omicron, .Upsilon, .Nu, .Iota],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon]
  ]
theorem v2_25_pair : verseCount .Greek v2_25 = 78 ∧ verseTotal .Greek v2_25 = 6773 := ⟨rfl, rfl⟩

/-- John 20:17 (Pym 153, 18066). -/
def v2_26 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_26_pair : verseCount .Greek v2_26 = 153 ∧ verseTotal .Greek v2_26 = 18066 := ⟨rfl, rfl⟩

/-- John 20:18 (Pym 80, 7527). -/
def v2_27 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta]
  ]
theorem v2_27_pair : verseCount .Greek v2_27 = 80 ∧ verseTotal .Greek v2_27 = 7527 := ⟨rfl, rfl⟩

/-- John 20:19 (Pym 154, 17679). -/
def v2_28 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Psi, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Mu, .Iota, .Alpha],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v2_28_pair : verseCount .Greek v2_28 = 154 ∧ verseTotal .Greek v2_28 = 17679 := ⟨rfl, rfl⟩

/-- John 20:20 (Pym 84, 9351). -/
def v2_29 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Epsilon, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu]
  ]
theorem v2_29_pair : verseCount .Greek v2_29 = 84 ∧ verseTotal .Greek v2_29 = 9351 := ⟨rfl, rfl⟩

/-- John 20:21 (Pym 72, 8257). -/
def v2_30 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Kappa, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Pi, .Epsilon, .Mu, .Pi, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_30_pair : verseCount .Greek v2_30 = 72 ∧ verseTotal .Greek v2_30 = 8257 := ⟨rfl, rfl⟩

/-- John 20:22 (Pym 54, 5657). -/
def v2_31 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Phi, .Upsilon, .Sigma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu]
  ]
theorem v2_31_pair : verseCount .Greek v2_31 = 54 ∧ verseTotal .Greek v2_31 = 5657 := ⟨rfl, rfl⟩

/-- John 20:23 (Pym 62, 8687). -/
def v2_32 : VerseOf .Greek := [
    [.Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Eta, .Tau, .Epsilon],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_32_pair : verseCount .Greek v2_32 = 62 ∧ verseTotal .Greek v2_32 = 8687 := ⟨rfl, rfl⟩

/-- John 20:24 (Pym 65, 8363). -/
def v2_33 : VerseOf .Greek := [
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Upsilon, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_33_pair : verseCount .Greek v2_33 = 65 ∧ verseTotal .Greek v2_33 = 8363 := ⟨rfl, rfl⟩

/-- John 20:25 (Pym 186, 26667). -/
def v2_34 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Iota, .Delta, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Rho, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Eta, .Lambda, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Omega],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega]
  ]
theorem v2_34_pair : verseCount .Greek v2_34 = 186 ∧ verseTotal .Greek v2_34 = 26667 := ⟨rfl, rfl⟩

/-- John 20:26 (Pym 127, 15740). -/
def v2_35 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Sigma, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Theta, .Upsilon, .Rho, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v2_35_pair : verseCount .Greek v2_35 = 127 ∧ verseTotal .Greek v2_35 = 15740 := ⟨rfl, rfl⟩

/-- John 20:27 (Pym 122, 14278). -/
def v2_36 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Theta, .Omega, .Mu, .Alpha],
    [.Phi, .Epsilon, .Rho, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Delta, .Alpha, .Kappa, .Tau, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega, .Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Rho, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Lambda, .Epsilon, .Upsilon, .Rho, .Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Gamma, .Iota, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_36_pair : verseCount .Greek v2_36 = 122 ∧ verseTotal .Greek v2_36 = 14278 := ⟨rfl, rfl⟩

/-- John 20:28 (Pym 46, 5240). -/
def v2_37 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_37_pair : verseCount .Greek v2_37 = 46 ∧ verseTotal .Greek v2_37 = 5240 := ⟨rfl, rfl⟩

/-- John 20:29 (Pym 73, 8166). -/
def v2_38 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v2_38_pair : verseCount .Greek v2_38 = 73 ∧ verseTotal .Greek v2_38 = 8166 := ⟨rfl, rfl⟩

/-- John 20:30 (Pym 90, 11175). -/
def v2_39 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega]
  ]
theorem v2_39_pair : verseCount .Greek v2_39 = 90 ∧ verseTotal .Greek v2_39 = 11175 := ⟨rfl, rfl⟩

/-- John 20:31 (Pym 104, 14632). -/
def v2_40 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_40_pair : verseCount .Greek v2_40 = 104 ∧ verseTotal .Greek v2_40 = 14632 := ⟨rfl, rfl⟩

/-- John 21:1 (Pym 93, 12125). -/
def v2_41 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Iota, .Beta, .Epsilon, .Rho, .Iota, .Alpha, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v2_41_pair : verseCount .Greek v2_41 = 93 ∧ verseTotal .Greek v2_41 = 12125 := ⟨rfl, rfl⟩

/-- John 21:2 (Pym 120, 11899). -/
def v2_42 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Upsilon, .Mu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Alpha, .Theta, .Alpha, .Nu, .Alpha, .Eta, .Lambda],
    [.Omicron],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Zeta, .Epsilon, .Beta, .Epsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Upsilon, .Omicron]
  ]
theorem v2_42_pair : verseCount .Greek v2_42 = 120 ∧ verseTotal .Greek v2_42 = 11899 := ⟨rfl, rfl⟩

/-- John 21:3 (Pym 128, 12634). -/
def v2_43 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Alpha, .Lambda, .Iota, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v2_43_pair : verseCount .Greek v2_43 = 128 ∧ verseTotal .Greek v2_43 = 12634 := ⟨rfl, rfl⟩

/-- John 21:4 (Pym 82, 7367). -/
def v2_44 : VerseOf .Greek := [
    [.Pi, .Rho, .Omega, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Eta, .Delta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_44_pair : verseCount .Greek v2_44 = 82 ∧ verseTotal .Greek v2_44 = 7367 := ⟨rfl, rfl⟩

/-- John 21:5 (Pym 63, 7430). -/
def v2_45 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon]
  ]
theorem v2_45_pair : verseCount .Greek v2_45 = 63 ∧ verseTotal .Greek v2_45 = 7430 := ⟨rfl, rfl⟩

/-- John 21:6 (Pym 120, 15028). -/
def v2_46 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Delta, .Epsilon, .Xi, .Iota, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Kappa, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu]
  ]
theorem v2_46_pair : verseCount .Greek v2_46 = 120 ∧ verseTotal .Greek v2_46 = 15028 := ⟨rfl, rfl⟩

/-- John 21:7 (Pym 153, 17301). -/
def v2_47 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Nu, .Delta, .Upsilon, .Tau, .Eta, .Nu],
    [.Delta, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Alpha, .Tau, .Omicron],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Gamma, .Upsilon, .Mu, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v2_47_pair : verseCount .Greek v2_47 = 153 ∧ verseTotal .Greek v2_47 = 17301 := ⟨rfl, rfl⟩

/-- John 21:8 (Pym 104, 14366). -/
def v2_48 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Alpha, .Rho, .Iota, .Omega],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Alpha, .Kappa, .Rho, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Eta, .Chi, .Omega, .Nu],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Sigma, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu]
  ]
theorem v2_48_pair : verseCount .Greek v2_48 = 104 ∧ verseTotal .Greek v2_48 = 14366 := ⟨rfl, rfl⟩

/-- John 21:9 (Pym 77, 5707). -/
def v2_49 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Alpha, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v2_49_pair : verseCount .Greek v2_49 = 77 ∧ verseTotal .Greek v2_49 = 5707 := ⟨rfl, rfl⟩

/-- John 21:10 (Pym 52, 7365). -/
def v2_50 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Omicron, .Psi, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Nu, .Upsilon, .Nu]
  ]
theorem v2_50_pair : verseCount .Greek v2_50 = 52 ∧ verseTotal .Greek v2_50 = 7365 := ⟨rfl, rfl⟩

/-- John 21:11 (Pym 123, 17340). -/
def v2_51 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Lambda, .Kappa, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Chi, .Theta, .Upsilon, .Omega, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Nu, .Tau, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Kappa, .Tau, .Upsilon, .Omicron, .Nu]
  ]
theorem v2_51_pair : verseCount .Greek v2_51 = 123 ∧ verseTotal .Greek v2_51 = 17340 := ⟨rfl, rfl⟩

/-- John 21:12 (Pym 99, 12270). -/
def v2_52 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Omicron, .Lambda, .Mu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Iota, .Delta, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_52_pair : verseCount .Greek v2_52 = 99 ∧ verseTotal .Greek v2_52 = 12270 := ⟨rfl, rfl⟩

/-- John 21:13 (Pym 67, 7772). -/
def v2_53 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Omicron, .Psi, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Iota, .Omega, .SigmaFinal]
  ]
theorem v2_53_pair : verseCount .Greek v2_53 = 67 ∧ verseTotal .Greek v2_53 = 7772 := ⟨rfl, rfl⟩

/-- John 21:14 (Pym 58, 6962). -/
def v2_54 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta, .Delta, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Rho, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v2_54_pair : verseCount .Greek v2_54 = 58 ∧ verseTotal .Greek v2_54 = 6962 := ⟨rfl, rfl⟩

/-- John 21:15 (Pym 128, 19029). -/
def v2_55 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Iota],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Sigma, .Upsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Iota, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Beta, .Omicron, .Sigma, .Kappa, .Epsilon],
    [.Tau, .Alpha],
    [.Alpha, .Rho, .Nu, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_55_pair : verseCount .Greek v2_55 = 128 ∧ verseTotal .Greek v2_55 = 19029 := ⟨rfl, rfl⟩

/-- John 21:16 (Pym 104, 13616). -/
def v2_56 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Sigma, .Upsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Iota, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Mu, .Alpha, .Iota, .Nu, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_56_pair : verseCount .Greek v2_56 = 104 ∧ verseTotal .Greek v2_56 = 13616 := ⟨rfl, rfl⟩

/-- John 21:17 (Pym 161, 22962). -/
def v2_57 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Omicron, .Upsilon],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Upsilon],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Phi, .Iota, .Lambda, .Omega],
    [.Sigma, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Beta, .Omicron, .Sigma, .Kappa, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_57_pair : verseCount .Greek v2_57 = 161 ∧ verseTotal .Greek v2_57 = 22962 := ⟨rfl, rfl⟩

/-- John 21:18 (Pym 135, 14572). -/
def v2_58 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .SigmaFinal],
    [.Nu, .Epsilon, .Omega, .Tau, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Zeta, .Omega, .Nu, .Nu, .Upsilon, .Epsilon, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Theta, .Epsilon, .Lambda, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Eta, .Rho, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Zeta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_58_pair : verseCount .Greek v2_58 = 135 ∧ verseTotal .Greek v2_58 = 14572 := ⟨rfl, rfl⟩

/-- John 21:19 (Pym 78, 9888). -/
def v2_59 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v2_59_pair : verseCount .Greek v2_59 = 78 ∧ verseTotal .Greek v2_59 = 9888 := ⟨rfl, rfl⟩

/-- John 21:20 (Pym 133, 13956). -/
def v2_60 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Alpha, .Phi, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omega],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v2_60_pair : verseCount .Greek v2_60 = 133 ∧ verseTotal .Greek v2_60 = 13956 := ⟨rfl, rfl⟩

/-- John 21:21 (Pym 46, 7134). -/
def v2_61 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota]
  ]
theorem v2_61_pair : verseCount .Greek v2_61 = 46 ∧ verseTotal .Greek v2_61 = 7134 := ⟨rfl, rfl⟩

/-- John 21:22 (Pym 66, 8524). -/
def v2_62 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Sigma, .Upsilon],
    [.Mu, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota]
  ]
theorem v2_62_pair : verseCount .Greek v2_62 = 66 ∧ verseTotal .Greek v2_62 = 8524 := ⟨rfl, rfl⟩

/-- John 21:23 (Pym 143, 16053). -/
def v2_63 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon]
  ]
theorem v2_63_pair : verseCount .Greek v2_63 = 143 ∧ verseTotal .Greek v2_63 = 16053 := ⟨rfl, rfl⟩

/-- John 21:24 (Pym 90, 11868). -/
def v2_64 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_64_pair : verseCount .Greek v2_64 = 90 ∧ verseTotal .Greek v2_64 = 11868 := ⟨rfl, rfl⟩

/-- John 21:25 (Pym 103, 8886). -/
def v2_65 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Tau, .Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Chi, .Omega, .Rho, .Eta, .Sigma, .Epsilon, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Gamma, .Rho, .Alpha, .Phi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Beta, .Iota, .Beta, .Lambda, .Iota, .Alpha]
  ]
theorem v2_65_pair : verseCount .Greek v2_65 = 103 ∧ verseTotal .Greek v2_65 = 8886 := ⟨rfl, rfl⟩
