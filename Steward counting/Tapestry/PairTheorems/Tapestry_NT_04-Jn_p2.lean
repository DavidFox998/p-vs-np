/-!
# The Tapestry — NT 04-Jn, part 2 of 3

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


/-- John 9:18 (Pym 103, 15217). -/
def v1_0 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Lambda, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Lambda, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v1_0_pair : verseCount .Greek v1_0 = 103 ∧ verseTotal .Greek v1_0 = 15217 := ⟨rfl, rfl⟩

/-- John 9:19 (Pym 90, 12461). -/
def v1_1 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Pi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v1_1_pair : verseCount .Greek v1_1 = 90 ∧ verseTotal .Greek v1_1 = 12461 := ⟨rfl, rfl⟩

/-- John 9:20 (Pym 84, 8632). -/
def v1_2 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta]
  ]
theorem v1_2_pair : verseCount .Greek v1_2 = 84 ∧ verseTotal .Greek v1_2 = 8632 := ⟨rfl, rfl⟩

/-- John 9:21 (Pym 115, 13471). -/
def v1_3 : VerseOf .Greek := [
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_3_pair : verseCount .Greek v1_3 = 115 ∧ verseTotal .Greek v1_3 = 13471 := ⟨rfl, rfl⟩

/-- John 9:22 (Pym 125, 14434). -/
def v1_4 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Nu, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Eta, .Sigma, .Eta],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_4_pair : verseCount .Greek v1_4 = 125 ∧ verseTotal .Greek v1_4 = 14434 := ⟨rfl, rfl⟩

/-- John 9:23 (Pym 56, 6644). -/
def v1_5 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Iota],
    [.Gamma, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon]
  ]
theorem v1_5_pair : verseCount .Greek v1_5 = 56 ∧ verseTotal .Greek v1_5 = 6644 := ⟨rfl, rfl⟩

/-- John 9:24 (Pym 110, 16252). -/
def v1_6 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_6_pair : verseCount .Greek v1_6 = 110 ∧ verseTotal .Greek v1_6 = 16252 := ⟨rfl, rfl⟩

/-- John 9:25 (Pym 67, 8008). -/
def v1_7 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega]
  ]
theorem v1_7_pair : verseCount .Greek v1_7 = 67 ∧ verseTotal .Greek v1_7 = 8008 := ⟨rfl, rfl⟩

/-- John 9:26 (Pym 51, 7547). -/
def v1_8 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_8_pair : verseCount .Greek v1_8 = 51 ∧ verseTotal .Greek v1_8 = 7547 := ⟨rfl, rfl⟩

/-- John 9:27 (Pym 96, 7776). -/
def v1_9 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta, .Delta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v1_9_pair : verseCount .Greek v1_9 = 96 ∧ verseTotal .Greek v1_9 = 7776 := ⟨rfl, rfl⟩

/-- John 9:28 (Pym 71, 7512). -/
def v1_10 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_10_pair : verseCount .Greek v1_10 = 71 ∧ verseTotal .Greek v1_10 = 7512 := ⟨rfl, rfl⟩

/-- John 9:29 (Pym 63, 5459). -/
def v1_11 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_11_pair : verseCount .Greek v1_11 = 63 ∧ verseTotal .Greek v1_11 = 5459 := ⟨rfl, rfl⟩

/-- John 9:30 (Pym 110, 12588). -/
def v1_12 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron],
    [.Theta, .Alpha, .Upsilon, .Mu, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu, .Omicron, .Iota, .Xi, .Epsilon, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_12_pair : verseCount .Greek v1_12 = 110 ∧ verseTotal .Greek v1_12 = 12588 := ⟨rfl, rfl⟩

/-- John 9:31 (Pym 83, 9045). -/
def v1_13 : VerseOf .Greek := [
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Omega, .Lambda, .Omega, .Nu],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Theta, .Epsilon, .Omicron, .Sigma, .Epsilon, .Beta, .Eta, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Theta, .Epsilon, .Lambda, .Eta, .Mu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota]
  ]
theorem v1_13_pair : verseCount .Greek v1_13 = 83 ∧ verseTotal .Greek v1_13 = 9045 := ⟨rfl, rfl⟩

/-- John 9:32 (Pym 61, 8708). -/
def v1_14 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Theta, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Nu, .Epsilon, .Omega, .Xi, .Epsilon, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_14_pair : verseCount .Greek v1_14 = 61 ∧ verseTotal .Greek v1_14 = 8708 := ⟨rfl, rfl⟩

/-- John 9:33 (Pym 40, 3904). -/
def v1_15 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v1_15_pair : verseCount .Greek v1_15 = 40 ∧ verseTotal .Greek v1_15 = 3904 := ⟨rfl, rfl⟩

/-- John 9:34 (Pym 86, 7462). -/
def v1_16 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega]
  ]
theorem v1_16_pair : verseCount .Greek v1_16 = 86 ∧ verseTotal .Greek v1_16 = 7462 := ⟨rfl, rfl⟩

/-- John 9:35 (Pym 82, 11542). -/
def v1_17 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_17_pair : verseCount .Greek v1_17 = 82 ∧ verseTotal .Greek v1_17 = 11542 := ⟨rfl, rfl⟩

/-- John 9:36 (Pym 58, 5507). -/
def v1_18 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_18_pair : verseCount .Greek v1_18 = 58 ∧ verseTotal .Greek v1_18 = 5507 := ⟨rfl, rfl⟩

/-- John 9:37 (Pym 59, 7541). -/
def v1_19 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Alpha, .Lambda, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_19_pair : verseCount .Greek v1_19 = 59 ∧ verseTotal .Greek v1_19 = 7541 := ⟨rfl, rfl⟩

/-- John 9:38 (Pym 37, 5642). -/
def v1_20 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_20_pair : verseCount .Greek v1_20 = 37 ∧ verseTotal .Greek v1_20 = 5642 := ⟨rfl, rfl⟩

/-- John 9:39 (Pym 101, 10265). -/
def v1_21 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Iota],
    [.Mu, .Eta],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_21_pair : verseCount .Greek v1_21 = 101 ∧ verseTotal .Greek v1_21 = 10265 := ⟨rfl, rfl⟩

/-- John 9:40 (Pym 74, 10518). -/
def v1_22 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v1_22_pair : verseCount .Greek v1_22 = 74 ∧ verseTotal .Greek v1_22 = 10518 := ⟨rfl, rfl⟩

/-- John 9:41 (Pym 87, 9076). -/
def v1_23 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Iota],
    [.Eta, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Eta],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v1_23_pair : verseCount .Greek v1_23 = 87 ∧ verseTotal .Greek v1_23 = 9076 := ⟨rfl, rfl⟩

/-- John 10:1 (Pym 114, 12025). -/
def v1_24 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha, .Chi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_24_pair : verseCount .Greek v1_24 = 114 ∧ verseTotal .Greek v1_24 = 12025 := ⟨rfl, rfl⟩

/-- John 10:2 (Pym 48, 6043). -/
def v1_25 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_25_pair : verseCount .Greek v1_25 = 48 ∧ verseTotal .Greek v1_25 = 6043 := ⟨rfl, rfl⟩

/-- John 10:3 (Pym 93, 12042). -/
def v1_26 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Theta, .Upsilon, .Rho, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_26_pair : verseCount .Greek v1_26 = 93 ∧ verseTotal .Greek v1_26 = 12042 := ⟨rfl, rfl⟩

/-- John 10:4 (Pym 92, 10990). -/
def v1_27 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_27_pair : verseCount .Greek v1_27 = 92 ∧ verseTotal .Greek v1_27 = 10990 := ⟨rfl, rfl⟩

/-- John 10:5 (Pym 80, 11588). -/
def v1_28 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Epsilon, .Upsilon, .Xi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Tau, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Phi, .Omega, .Nu, .Eta, .Nu]
  ]
theorem v1_28_pair : verseCount .Greek v1_28 = 80 ∧ verseTotal .Greek v1_28 = 11588 := ⟨rfl, rfl⟩

/-- John 10:6 (Pym 74, 7128). -/
def v1_29 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Eta, .Nu],
    [.Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_29_pair : verseCount .Greek v1_29 = 74 ∧ verseTotal .Greek v1_29 = 7128 := ⟨rfl, rfl⟩

/-- John 10:7 (Pym 68, 8640). -/
def v1_30 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_30_pair : verseCount .Greek v1_30 = 68 ∧ verseTotal .Greek v1_30 = 8640 := ⟨rfl, rfl⟩

/-- John 10:8 (Pym 70, 6925). -/
def v1_31 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Sigma, .Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Sigma, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha]
  ]
theorem v1_31_pair : verseCount .Greek v1_31 = 70 ∧ verseTotal .Greek v1_31 = 6925 := ⟨rfl, rfl⟩

/-- John 10:9 (Pym 84, 7517). -/
def v1_32 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Eta],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_32_pair : verseCount .Greek v1_32 = 84 ∧ verseTotal .Greek v1_32 = 7517 := ⟨rfl, rfl⟩

/-- John 10:10 (Pym 85, 10161). -/
def v1_33 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Lambda, .Epsilon, .Psi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Upsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Sigma, .Eta],
    [.Epsilon, .Gamma, .Omega],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Epsilon, .Chi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_33_pair : verseCount .Greek v1_33 = 85 ∧ verseTotal .Greek v1_33 = 10161 := ⟨rfl, rfl⟩

/-- John 10:11 (Pym 68, 9323). -/
def v1_34 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_34_pair : verseCount .Greek v1_34 = 68 ∧ verseTotal .Greek v1_34 = 9323 := ⟨rfl, rfl⟩

/-- John 10:12 (Pym 129, 13521). -/
def v1_35 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Theta, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Upsilon, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Iota, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Epsilon, .Upsilon, .Gamma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Upsilon, .Kappa, .Omicron, .SigmaFinal],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Zeta, .Epsilon, .Iota]
  ]
theorem v1_35_pair : verseCount .Greek v1_35 = 129 ∧ verseTotal .Greek v1_35 = 13521 := ⟨rfl, rfl⟩

/-- John 10:13 (Pym 45, 7414). -/
def v1_36 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Mu, .Iota, .Sigma, .Theta, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_36_pair : verseCount .Greek v1_36 = 45 ∧ verseTotal .Greek v1_36 = 7414 := ⟨rfl, rfl⟩

/-- John 10:14 (Pym 55, 6039). -/
def v1_37 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Upsilon, .Sigma, .Iota],
    [.Mu, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha]
  ]
theorem v1_37_pair : verseCount .Greek v1_37 = 55 ∧ verseTotal .Greek v1_37 = 6039 := ⟨rfl, rfl⟩

/-- John 10:15 (Pym 76, 12518). -/
def v1_38 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Iota, .Theta, .Eta, .Mu, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu]
  ]
theorem v1_38_pair : verseCount .Greek v1_38 = 76 ∧ verseTotal .Greek v1_38 = 12518 := ⟨rfl, rfl⟩

/-- John 10:16 (Pym 116, 11271). -/
def v1_39 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Mu, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Mu, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Mu, .Eta, .Nu]
  ]
theorem v1_39_pair : verseCount .Greek v1_39 = 116 ∧ verseTotal .Greek v1_39 = 11271 := ⟨rfl, rfl⟩

/-- John 10:17 (Pym 61, 7860). -/
def v1_40 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Iota, .Theta, .Eta, .Mu, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_40_pair : verseCount .Greek v1_40 = 61 ∧ verseTotal .Greek v1_40 = 7860 := ⟨rfl, rfl⟩

/-- John 10:18 (Pym 138, 16078). -/
def v1_41 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Iota, .Theta, .Eta, .Mu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Theta, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_41_pair : verseCount .Greek v1_41 = 138 ∧ verseTotal .Greek v1_41 = 16078 := ⟨rfl, rfl⟩

/-- John 10:19 (Pym 53, 6568). -/
def v1_42 : VerseOf .Greek := [
    [.Sigma, .Chi, .Iota, .Sigma, .Mu, .Alpha],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_42_pair : verseCount .Greek v1_42 = 53 ∧ verseTotal .Greek v1_42 = 6568 := ⟨rfl, rfl⟩

/-- John 10:20 (Pym 59, 5733). -/
def v1_43 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_43_pair : verseCount .Greek v1_43 = 59 ∧ verseTotal .Greek v1_43 = 5733 := ⟨rfl, rfl⟩

/-- John 10:21 (Pym 86, 8660). -/
def v1_44 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Omicron, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omega, .Nu],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota]
  ]
theorem v1_44_pair : verseCount .Greek v1_44 = 86 ∧ verseTotal .Greek v1_44 = 8660 := ⟨rfl, rfl⟩

/-- John 10:22 (Pym 47, 4917). -/
def v1_45 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Iota, .Nu, .Iota, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu],
    [.Eta, .Nu]
  ]
theorem v1_45_pair : verseCount .Greek v1_45 = 47 ∧ verseTotal .Greek v1_45 = 4917 := ⟨rfl, rfl⟩

/-- John 10:23 (Pym 48, 6889). -/
def v1_46 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Tau, .Omicron, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Lambda, .Omicron, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_46_pair : verseCount .Greek v1_46 = 48 ∧ verseTotal .Greek v1_46 = 6889 := ⟨rfl, rfl⟩

/-- John 10:24 (Pym 95, 12905). -/
def v1_47 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Upsilon, .Kappa, .Lambda, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon],
    [.Eta, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha]
  ]
theorem v1_47_pair : verseCount .Greek v1_47 = 95 ∧ verseTotal .Greek v1_47 = 12905 := ⟨rfl, rfl⟩

/-- John 10:25 (Pym 102, 13267). -/
def v1_48 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_48_pair : verseCount .Greek v1_48 = 102 ∧ verseTotal .Greek v1_48 = 13267 := ⟨rfl, rfl⟩

/-- John 10:26 (Pym 50, 8495). -/
def v1_49 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_49_pair : verseCount .Greek v1_49 = 50 ∧ verseTotal .Greek v1_49 = 8495 := ⟨rfl, rfl⟩

/-- John 10:27 (Pym 67, 9889). -/
def v1_50 : VerseOf .Greek := [
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Beta, .Alpha, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_50_pair : verseCount .Greek v1_50 = 67 ∧ verseTotal .Greek v1_50 = 9889 := ⟨rfl, rfl⟩

/-- John 10:28 (Pym 88, 12655). -/
def v1_51 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Alpha, .Rho, .Pi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_51_pair : verseCount .Greek v1_51 = 88 ∧ verseTotal .Greek v1_51 = 12655 := ⟨rfl, rfl⟩

/-- John 10:29 (Pym 81, 9684). -/
def v1_52 : VerseOf .Greek := [
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Rho, .Pi, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v1_52_pair : verseCount .Greek v1_52 = 81 ∧ verseTotal .Greek v1_52 = 9684 := ⟨rfl, rfl⟩

/-- John 10:30 (Pym 19, 1753). -/
def v1_53 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu]
  ]
theorem v1_53_pair : verseCount .Greek v1_53 = 19 ∧ verseTotal .Greek v1_53 = 1753 := ⟨rfl, rfl⟩

/-- John 10:31 (Pym 50, 5017). -/
def v1_54 : VerseOf .Greek := [
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Lambda, .Iota, .Theta, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_54_pair : verseCount .Greek v1_54 = 50 ∧ verseTotal .Greek v1_54 = 5017 := ⟨rfl, rfl⟩

/-- John 10:32 (Pym 84, 7166). -/
def v1_55 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Alpha],
    [.Epsilon, .Delta, .Epsilon, .Iota, .Xi, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Omicron, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Iota, .Theta, .Alpha, .Zeta, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_55_pair : verseCount .Greek v1_55 = 84 ∧ verseTotal .Greek v1_55 = 7166 := ⟨rfl, rfl⟩

/-- John 10:33 (Pym 105, 10786). -/
def v1_56 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Iota, .Theta, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v1_56_pair : verseCount .Greek v1_56 = 105 ∧ verseTotal .Greek v1_56 = 10786 := ⟨rfl, rfl⟩

/-- John 10:34 (Pym 70, 8887). -/
def v1_57 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Alpha],
    [.Theta, .Epsilon, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_57_pair : verseCount .Greek v1_57 = 70 ∧ verseTotal .Greek v1_57 = 8887 := ⟨rfl, rfl⟩

/-- John 10:35 (Pym 72, 7259). -/
def v1_58 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Lambda, .Upsilon, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta]
  ]
theorem v1_58_pair : verseCount .Greek v1_58 = 72 ∧ verseTotal .Greek v1_58 = 7259 := ⟨rfl, rfl⟩

/-- John 10:36 (Pym 87, 7731). -/
def v1_59 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_59_pair : verseCount .Greek v1_59 = 87 ∧ verseTotal .Greek v1_59 = 7731 := ⟨rfl, rfl⟩

/-- John 10:37 (Pym 40, 5359). -/
def v1_60 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota]
  ]
theorem v1_60_pair : verseCount .Greek v1_60 = 40 ∧ verseTotal .Greek v1_60 = 5359 := ⟨rfl, rfl⟩

/-- John 10:38 (Pym 93, 11044). -/
def v1_61 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Kappa, .Alpha, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota]
  ]
theorem v1_61_pair : verseCount .Greek v1_61 = 93 ∧ verseTotal .Greek v1_61 = 11044 := ⟨rfl, rfl⟩

/-- John 10:39 (Pym 52, 5921). -/
def v1_62 : VerseOf .Greek := [
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Alpha, .Sigma, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_62_pair : verseCount .Greek v1_62 = 52 ∧ verseTotal .Greek v1_62 = 5921 := ⟨rfl, rfl⟩

/-- John 10:40 (Pym 85, 8354). -/
def v1_63 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Omicron, .Rho, .Delta, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Pi, .Tau, .Iota, .Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_63_pair : verseCount .Greek v1_63 = 85 ∧ verseTotal .Greek v1_63 = 8354 := ⟨rfl, rfl⟩

/-- John 10:41 (Pym 104, 8717). -/
def v1_64 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Iota, .Omega, .Alpha, .Nu, .Nu, .Eta, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Eta, .Theta, .Eta],
    [.Eta, .Nu]
  ]
theorem v1_64_pair : verseCount .Greek v1_64 = 104 ∧ verseTotal .Greek v1_64 = 8717 := ⟨rfl, rfl⟩

/-- John 10:42 (Pym 31, 2648). -/
def v1_65 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_65_pair : verseCount .Greek v1_65 = 31 ∧ verseTotal .Greek v1_65 = 2648 := ⟨rfl, rfl⟩

/-- John 11:1 (Pym 72, 7033). -/
def v1_66 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omega, .Mu, .Eta, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_66_pair : verseCount .Greek v1_66 = 72 ∧ verseTotal .Greek v1_66 = 7033 := ⟨rfl, rfl⟩

/-- John 11:2 (Pym 96, 9923). -/
def v1_67 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Eta],
    [.Alpha, .Lambda, .Epsilon, .Iota, .Psi, .Alpha, .Sigma, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Mu, .Upsilon, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Mu, .Alpha, .Xi, .Alpha, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Rho, .Iota, .Xi, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Eta, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v1_67_pair : verseCount .Greek v1_67 = 96 ∧ verseTotal .Greek v1_67 = 9923 := ⟨rfl, rfl⟩

/-- John 11:3 (Pym 62, 5463). -/
def v1_68 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Iota, .Delta, .Epsilon],
    [.Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota]
  ]
theorem v1_68_pair : verseCount .Greek v1_68 = 62 ∧ verseTotal .Greek v1_68 = 5463 := ⟨rfl, rfl⟩

/-- John 11:4 (Pym 104, 11083). -/
def v1_69 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Eta],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_69_pair : verseCount .Greek v1_69 = 104 ∧ verseTotal .Greek v1_69 = 11083 := ⟨rfl, rfl⟩

/-- John 11:5 (Pym 54, 4225). -/
def v1_70 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu]
  ]
theorem v1_70_pair : verseCount .Greek v1_70 = 54 ∧ verseTotal .Greek v1_70 = 4225 := ⟨rfl, rfl⟩

/-- John 11:6 (Pym 54, 6859). -/
def v1_71 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Omega],
    [.Eta, .Nu],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Delta, .Upsilon, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v1_71_pair : verseCount .Greek v1_71 = 54 ∧ verseTotal .Greek v1_71 = 6859 := ⟨rfl, rfl⟩

/-- John 11:7 (Pym 57, 5278). -/
def v1_72 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Epsilon, .Iota, .Tau, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu]
  ]
theorem v1_72_pair : verseCount .Greek v1_72 = 57 ∧ verseTotal .Greek v1_72 = 5278 := ⟨rfl, rfl⟩

/-- John 11:8 (Pym 74, 6235). -/
def v1_73 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Rho, .Alpha, .Beta, .Beta, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Sigma, .Epsilon],
    [.Lambda, .Iota, .Theta, .Alpha, .Sigma, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_73_pair : verseCount .Greek v1_73 = 74 ∧ verseTotal .Greek v1_73 = 6235 := ⟨rfl, rfl⟩

/-- John 11:9 (Pym 106, 13647). -/
def v1_74 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Omega, .Rho, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Beta, .Lambda, .Epsilon, .Pi, .Epsilon, .Iota]
  ]
theorem v1_74_pair : verseCount .Greek v1_74 = 106 ∧ verseTotal .Greek v1_74 = 13647 := ⟨rfl, rfl⟩

/-- John 11:10 (Pym 57, 8098). -/
def v1_75 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Tau, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_75_pair : verseCount .Greek v1_75 = 57 ∧ verseTotal .Greek v1_75 = 8098 := ⟨rfl, rfl⟩

/-- John 11:11 (Pym 89, 9699). -/
def v1_76 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Xi, .Upsilon, .Pi, .Nu, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_76_pair : verseCount .Greek v1_76 = 89 ∧ verseTotal .Greek v1_76 = 9699 := ⟨rfl, rfl⟩

/-- John 11:12 (Pym 47, 5183). -/
def v1_77 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Iota, .Mu, .Eta, .Tau, .Alpha, .Iota],
    [.Sigma, .Omega, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_77_pair : verseCount .Greek v1_77 = 47 ∧ verseTotal .Greek v1_77 = 5183 := ⟨rfl, rfl⟩

/-- John 11:13 (Pym 82, 8720). -/
def v1_78 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_78_pair : verseCount .Greek v1_78 = 82 ∧ verseTotal .Greek v1_78 = 8720 := ⟨rfl, rfl⟩

/-- John 11:14 (Pym 48, 4394). -/
def v1_79 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu]
  ]
theorem v1_79_pair : verseCount .Greek v1_79 = 48 ∧ verseTotal .Greek v1_79 = 4394 := ⟨rfl, rfl⟩

/-- John 11:15 (Pym 60, 7014). -/
def v1_80 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Omega],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Mu, .Eta, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_80_pair : verseCount .Greek v1_80 = 60 ∧ verseTotal .Greek v1_80 = 7014 := ⟨rfl, rfl⟩

/-- John 11:16 (Pym 80, 8656). -/
def v1_81 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Upsilon, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Mu, .Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_81_pair : verseCount .Greek v1_81 = 80 ∧ verseTotal .Greek v1_81 = 8656 := ⟨rfl, rfl⟩

/-- John 11:17 (Pym 59, 8268). -/
def v1_82 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omega]
  ]
theorem v1_82_pair : verseCount .Greek v1_82 = 59 ∧ verseTotal .Greek v1_82 = 8268 := ⟨rfl, rfl⟩

/-- John 11:18 (Pym 52, 6678). -/
def v1_83 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Tau, .Alpha, .Delta, .Iota, .Omega, .Nu],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v1_83_pair : verseCount .Greek v1_83 = 52 ∧ verseTotal .Greek v1_83 = 6678 := ⟨rfl, rfl⟩

/-- John 11:19 (Pym 90, 9737). -/
def v1_84 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Eta, .Sigma, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon]
  ]
theorem v1_84_pair : verseCount .Greek v1_84 = 90 ∧ verseTotal .Greek v1_84 = 9737 := ⟨rfl, rfl⟩

/-- John 11:20 (Pym 71, 9961). -/
def v1_85 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Iota, .Kappa, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Epsilon, .Zeta, .Epsilon, .Tau, .Omicron]
  ]
theorem v1_85_pair : verseCount .Greek v1_85 = 71 ∧ verseTotal .Greek v1_85 = 9961 := ⟨rfl, rfl⟩

/-- John 11:21 (Pym 63, 6136). -/
def v1_86 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Eta, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_86_pair : verseCount .Greek v1_86 = 63 ∧ verseTotal .Greek v1_86 = 6136 := ⟨rfl, rfl⟩

/-- John 11:22 (Pym 44, 4052). -/
def v1_87 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Sigma, .Alpha],
    [.Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal]
  ]
theorem v1_87_pair : verseCount .Greek v1_87 = 44 ∧ verseTotal .Greek v1_87 = 4052 := ⟨rfl, rfl⟩

/-- John 11:23 (Pym 38, 4346). -/
def v1_88 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_88_pair : verseCount .Greek v1_88 = 38 ∧ verseTotal .Greek v1_88 = 4346 := ⟨rfl, rfl⟩

/-- John 11:24 (Pym 61, 6016). -/
def v1_89 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_89_pair : verseCount .Greek v1_89 = 61 ∧ verseTotal .Greek v1_89 = 6016 := ⟨rfl, rfl⟩

/-- John 11:25 (Pym 72, 7516). -/
def v1_90 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_90_pair : verseCount .Greek v1_90 = 72 ∧ verseTotal .Greek v1_90 = 7516 := ⟨rfl, rfl⟩

/-- John 11:26 (Pym 63, 7964). -/
def v1_91 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Zeta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_91_pair : verseCount .Greek v1_91 = 63 ∧ verseTotal .Greek v1_91 = 7964 := ⟨rfl, rfl⟩

/-- John 11:27 (Pym 79, 10903). -/
def v1_92 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Nu, .Alpha, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_92_pair : verseCount .Greek v1_92 = 79 ∧ verseTotal .Greek v1_92 = 10903 := ⟨rfl, rfl⟩

/-- John 11:28 (Pym 95, 9690). -/
def v1_93 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Lambda, .Alpha, .Theta, .Rho, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v1_93_pair : verseCount .Greek v1_93 = 95 ∧ verseTotal .Greek v1_93 = 9690 := ⟨rfl, rfl⟩

/-- John 11:29 (Pym 45, 5679). -/
def v1_94 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Delta, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Eta, .Gamma, .Epsilon, .Rho, .Theta, .Eta],
    [.Tau, .Alpha, .Chi, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Epsilon, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_94_pair : verseCount .Greek v1_94 = 45 ∧ verseTotal .Greek v1_94 = 5679 := ⟨rfl, rfl⟩

/-- John 11:30 (Pym 71, 10525). -/
def v1_95 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Pi, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Omega, .Mu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Eta, .Nu],
    [.Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Tau, .Omicron, .Pi, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha]
  ]
theorem v1_95_pair : verseCount .Greek v1_95 = 71 ∧ verseTotal .Greek v1_95 = 10525 := ⟨rfl, rfl⟩

/-- John 11:31 (Pym 158, 14673). -/
def v1_96 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Mu, .Upsilon, .Theta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Chi, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota]
  ]
theorem v1_96_pair : verseCount .Greek v1_96 = 158 ∧ verseTotal .Greek v1_96 = 14673 := ⟨rfl, rfl⟩

/-- John 11:32 (Pym 111, 14094). -/
def v1_97 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Omega, .SigmaFinal],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Iota],
    [.Eta, .SigmaFinal],
    [.Omega, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Theta, .Alpha, .Nu, .Epsilon, .Nu],
    [.Omicron],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .SigmaFinal]
  ]
theorem v1_97_pair : verseCount .Greek v1_97 = 111 ∧ verseTotal .Greek v1_97 = 14094 := ⟨rfl, rfl⟩

/-- John 11:33 (Pym 109, 13051). -/
def v1_98 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Lambda, .Alpha, .Iota, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Rho, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_98_pair : verseCount .Greek v1_98 = 109 ∧ verseTotal .Greek v1_98 = 13051 := ⟨rfl, rfl⟩

/-- John 11:34 (Pym 53, 6236). -/
def v1_99 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Theta, .Epsilon, .Iota, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon]
  ]
theorem v1_99_pair : verseCount .Greek v1_99 = 53 ∧ verseTotal .Greek v1_99 = 6236 := ⟨rfl, rfl⟩

/-- John 11:35 (Pym 16, 1743). -/
def v1_100 : VerseOf .Greek := [
    [.Epsilon, .Delta, .Alpha, .Kappa, .Rho, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_100_pair : verseCount .Greek v1_100 = 16 ∧ verseTotal .Greek v1_100 = 1743 := ⟨rfl, rfl⟩

/-- John 11:36 (Pym 36, 3818). -/
def v1_101 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Pi, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_101_pair : verseCount .Greek v1_101 = 36 ∧ verseTotal .Greek v1_101 = 3818 := ⟨rfl, rfl⟩

/-- John 11:37 (Pym 91, 11696). -/
def v1_102 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Upsilon, .Phi, .Lambda, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta]
  ]
theorem v1_102_pair : verseCount .Greek v1_102 = 91 ∧ verseTotal .Greek v1_102 = 11696 := ⟨rfl, rfl⟩

/-- John 11:38 (Pym 87, 9328). -/
def v1_103 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Mu, .Beta, .Rho, .Iota, .Mu, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Pi, .Eta, .Lambda, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Iota, .Theta, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_103_pair : verseCount .Greek v1_103 = 87 ∧ verseTotal .Greek v1_103 = 9328 := ⟨rfl, rfl⟩

/-- John 11:39 (Pym 93, 9654). -/
def v1_104 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Eta, .Delta, .Eta],
    [.Omicron, .Zeta, .Epsilon, .Iota],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Tau, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_104_pair : verseCount .Greek v1_104 = 93 ∧ verseTotal .Greek v1_104 = 9654 := ⟨rfl, rfl⟩

/-- John 11:40 (Pym 60, 7119). -/
def v1_105 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Psi, .Eta],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_105_pair : verseCount .Greek v1_105 = 60 ∧ verseTotal .Greek v1_105 = 7119 := ⟨rfl, rfl⟩

/-- John 11:41 (Pym 82, 10691). -/
def v1_106 : VerseOf .Greek := [
    [.Eta, .Rho, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_106_pair : verseCount .Greek v1_106 = 82 ∧ verseTotal .Greek v1_106 = 10691 := ⟨rfl, rfl⟩

/-- John 11:42 (Pym 94, 11222). -/
def v1_107 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Eta, .Delta, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_107_pair : verseCount .Greek v1_107 = 94 ∧ verseTotal .Greek v1_107 = 11222 := ⟨rfl, rfl⟩

/-- John 11:43 (Pym 47, 5796). -/
def v1_108 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Epsilon],
    [.Delta, .Epsilon, .Upsilon, .Rho, .Omicron],
    [.Epsilon, .Xi, .Omega]
  ]
theorem v1_108_pair : verseCount .Greek v1_108 = 47 ∧ verseTotal .Greek v1_108 = 5796 := ⟨rfl, rfl⟩

/-- John 11:44 (Pym 135, 15465). -/
def v1_109 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Epsilon, .Iota, .Rho, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Omicron, .Psi, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon, .Delta, .Alpha, .Rho, .Iota, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Delta, .Epsilon, .Delta, .Epsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_109_pair : verseCount .Greek v1_109 = 135 ∧ verseTotal .Greek v1_109 = 15465 := ⟨rfl, rfl⟩

/-- John 11:45 (Pym 85, 8217). -/
def v1_110 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_110_pair : verseCount .Greek v1_110 = 85 ∧ verseTotal .Greek v1_110 = 8217 := ⟨rfl, rfl⟩

/-- John 11:46 (Pym 68, 7825). -/
def v1_111 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_111_pair : verseCount .Greek v1_111 = 68 ∧ verseTotal .Greek v1_111 = 7825 := ⟨rfl, rfl⟩

/-- John 11:47 (Pym 98, 8997). -/
def v1_112 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha]
  ]
theorem v1_112_pair : verseCount .Greek v1_112 = 98 ∧ verseTotal .Greek v1_112 = 8997 := ⟨rfl, rfl⟩

/-- John 11:48 (Pym 102, 13369). -/
def v1_113 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Phi, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_113_pair : verseCount .Greek v1_113 = 102 ∧ verseTotal .Greek v1_113 = 13369 := ⟨rfl, rfl⟩

/-- John 11:49 (Pym 81, 11115). -/
def v1_114 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v1_114_pair : verseCount .Greek v1_114 = 81 ∧ verseTotal .Greek v1_114 = 11115 := ⟨rfl, rfl⟩

/-- John 11:50 (Pym 84, 8122). -/
def v1_115 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Lambda, .Omicron, .Gamma, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Omicron, .Lambda, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_115_pair : verseCount .Greek v1_115 = 84 ∧ verseTotal .Greek v1_115 = 8122 := ⟨rfl, rfl⟩

/-- John 11:51 (Pym 108, 14113). -/
def v1_116 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_116_pair : verseCount .Greek v1_116 = 108 ∧ verseTotal .Greek v1_116 = 14113 := ⟨rfl, rfl⟩

/-- John 11:52 (Pym 76, 7586). -/
def v1_117 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Tau, .Epsilon, .Kappa, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Delta, .Iota, .Epsilon, .Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Alpha],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu]
  ]
theorem v1_117_pair : verseCount .Greek v1_117 = 76 ∧ verseTotal .Greek v1_117 = 7586 := ⟨rfl, rfl⟩

/-- John 11:53 (Pym 53, 5772). -/
def v1_118 : VerseOf .Greek := [
    [.Alpha, .Pi],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_118_pair : verseCount .Greek v1_118 = 53 ∧ verseTotal .Greek v1_118 = 5772 := ⟨rfl, rfl⟩

/-- John 11:54 (Pym 141, 13301). -/
def v1_119 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Pi, .Alpha, .Tau, .Epsilon, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Rho, .Eta, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Phi, .Rho, .Alpha, .Iota, .Mu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu]
  ]
theorem v1_119_pair : verseCount .Greek v1_119 = 141 ∧ verseTotal .Greek v1_119 = 13301 := ⟨rfl, rfl⟩

/-- John 11:55 (Pym 97, 13101). -/
def v1_120 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Sigma, .Alpha, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Nu, .Iota, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_120_pair : verseCount .Greek v1_120 = 97 ∧ verseTotal .Greek v1_120 = 13101 := ⟨rfl, rfl⟩

/-- John 11:56 (Pym 89, 10159). -/
def v1_121 : VerseOf .Greek := [
    [.Epsilon, .Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu]
  ]
theorem v1_121_pair : verseCount .Greek v1_121 = 89 ∧ verseTotal .Greek v1_121 = 10159 := ⟨rfl, rfl⟩

/-- John 11:57 (Pym 87, 10511). -/
def v1_122 : VerseOf .Greek := [
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Gamma, .Nu, .Omega],
    [.Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Mu, .Eta, .Nu, .Upsilon, .Sigma, .Eta],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_122_pair : verseCount .Greek v1_122 = 87 ∧ verseTotal .Greek v1_122 = 10511 := ⟨rfl, rfl⟩

/-- John 12:1 (Pym 81, 8222). -/
def v1_123 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron],
    [.Epsilon, .Xi],
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Eta, .Theta, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_123_pair : verseCount .Greek v1_123 = 81 ∧ verseTotal .Greek v1_123 = 8222 := ⟨rfl, rfl⟩

/-- John 12:2 (Pym 81, 8240). -/
def v1_124 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Alpha, .Rho, .Theta, .Alpha],
    [.Delta, .Iota, .Eta, .Kappa, .Omicron, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_124_pair : verseCount .Greek v1_124 = 81 ∧ verseTotal .Greek v1_124 = 8240 := ⟨rfl, rfl⟩

/-- John 12:3 (Pym 149, 17780). -/
def v1_125 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha, .Mu],
    [.Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Lambda, .Iota, .Tau, .Rho, .Alpha, .Nu],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Rho, .Delta, .Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Tau, .Iota, .Mu, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Epsilon, .Iota, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Mu, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Theta, .Rho, .Iota, .Xi, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Epsilon],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Sigma, .Mu, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Upsilon, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_125_pair : verseCount .Greek v1_125 = 149 ∧ verseTotal .Greek v1_125 = 17780 := ⟨rfl, rfl⟩

/-- John 12:4 (Pym 65, 8387). -/
def v1_126 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Alpha, .Iota]
  ]
theorem v1_126_pair : verseCount .Greek v1_126 = 65 ∧ verseTotal .Greek v1_126 = 8387 := ⟨rfl, rfl⟩

/-- John 12:5 (Pym 59, 7959). -/
def v1_127 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Mu, .Upsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Rho, .Alpha, .Theta, .Eta],
    [.Tau, .Rho, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omega, .Nu],
    [.Delta, .Eta, .Nu, .Alpha, .Rho, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Theta, .Eta],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_127_pair : verseCount .Greek v1_127 = 59 ∧ verseTotal .Greek v1_127 = 7959 := ⟨rfl, rfl⟩

/-- John 12:6 (Pym 96, 14012). -/
def v1_128 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Tau, .Omega, .Chi, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Lambda, .Epsilon, .Pi, .Tau, .Eta, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omicron, .Kappa, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Nu]
  ]
theorem v1_128_pair : verseCount .Greek v1_128 = 96 ∧ verseTotal .Greek v1_128 = 14012 := ⟨rfl, rfl⟩

/-- John 12:7 (Pym 66, 8183). -/
def v1_129 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Tau, .Alpha, .Phi, .Iota, .Alpha, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_129_pair : verseCount .Greek v1_129 = 66 ∧ verseTotal .Greek v1_129 = 8183 := ⟨rfl, rfl⟩

/-- John 12:8 (Pym 54, 9105). -/
def v1_130 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Upsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_130_pair : verseCount .Greek v1_130 = 54 ∧ verseTotal .Greek v1_130 = 9105 := ⟨rfl, rfl⟩

/-- John 12:9 (Pym 111, 12011). -/
def v1_131 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v1_131_pair : verseCount .Greek v1_131 = 111 ∧ verseTotal .Greek v1_131 = 12011 := ⟨rfl, rfl⟩

/-- John 12:10 (Pym 53, 5020). -/
def v1_132 : VerseOf .Greek := [
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_132_pair : verseCount .Greek v1_132 = 53 ∧ verseTotal .Greek v1_132 = 5020 := ⟨rfl, rfl⟩

/-- John 12:11 (Pym 57, 7135). -/
def v1_133 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Delta, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Pi, .Eta, .Gamma, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_133_pair : verseCount .Greek v1_133 = 57 ∧ verseTotal .Greek v1_133 = 7135 := ⟨rfl, rfl⟩

/-- John 12:12 (Pym 79, 9661). -/
def v1_134 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_134_pair : verseCount .Greek v1_134 = 79 ∧ verseTotal .Greek v1_134 = 9661 := ⟨rfl, rfl⟩

/-- John 12:13 (Pym 125, 13756). -/
def v1_135 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Beta, .Alpha, .Iota, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Zeta, .Omicron, .Nu],
    [.Omega, .Sigma, .Alpha, .Nu, .Nu, .Alpha],
    [.Epsilon, .Upsilon, .Lambda, .Omicron, .Gamma, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda]
  ]
theorem v1_135_pair : verseCount .Greek v1_135 = 125 ∧ verseTotal .Greek v1_135 = 13756 := ⟨rfl, rfl⟩

/-- John 12:14 (Pym 56, 5791). -/
def v1_136 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v1_136_pair : verseCount .Greek v1_136 = 56 ∧ verseTotal .Greek v1_136 = 5791 := ⟨rfl, rfl⟩

/-- John 12:15 (Pym 62, 8182). -/
def v1_137 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Theta, .Upsilon, .Gamma, .Alpha, .Tau, .Eta, .Rho],
    [.Sigma, .Iota, .Omega, .Nu],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omega, .Lambda, .Omicron, .Nu],
    [.Omicron, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_137_pair : verseCount .Greek v1_137 = 62 ∧ verseTotal .Greek v1_137 = 8182 := ⟨rfl, rfl⟩

/-- John 12:16 (Pym 117, 15150). -/
def v1_138 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Mu, .Nu, .Eta, .Sigma, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Eta, .Nu],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_138_pair : verseCount .Greek v1_138 = 117 ∧ verseTotal .Greek v1_138 = 15150 := ⟨rfl, rfl⟩

/-- John 12:17 (Pym 86, 11130). -/
def v1_139 : VerseOf .Greek := [
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Omega, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Zeta, .Alpha, .Rho, .Omicron, .Nu],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Nu, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu]
  ]
theorem v1_139_pair : verseCount .Greek v1_139 = 86 ∧ verseTotal .Greek v1_139 = 11130 := ⟨rfl, rfl⟩

/-- John 12:18 (Pym 70, 9010). -/
def v1_140 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Eta, .Nu, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Omicron, .Nu]
  ]
theorem v1_140_pair : verseCount .Greek v1_140 = 70 ∧ verseTotal .Greek v1_140 = 9010 := ⟨rfl, rfl⟩

/-- John 12:19 (Pym 84, 10965). -/
def v1_141 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omega, .Phi, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Epsilon, .Nu]
  ]
theorem v1_141_pair : verseCount .Greek v1_141 = 84 ∧ verseTotal .Greek v1_141 = 10965 := ⟨rfl, rfl⟩

/-- John 12:20 (Pym 60, 6816). -/
def v1_142 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta]
  ]
theorem v1_142_pair : verseCount .Greek v1_142 = 60 ∧ verseTotal .Greek v1_142 = 6816 := ⟨rfl, rfl⟩

/-- John 12:21 (Pym 97, 11331). -/
def v1_143 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omega],
    [.Tau, .Omega],
    [.Alpha, .Pi, .Omicron],
    [.Beta, .Eta, .Theta, .Sigma, .Alpha, .Iota, .Delta, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Alpha, .Lambda, .Iota, .Lambda, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Omega, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu]
  ]
theorem v1_143_pair : verseCount .Greek v1_143 = 97 ∧ verseTotal .Greek v1_143 = 11331 := ⟨rfl, rfl⟩

/-- John 12:22 (Pym 75, 8396). -/
def v1_144 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon]
  ]
theorem v1_144_pair : verseCount .Greek v1_144 = 75 ∧ verseTotal .Greek v1_144 = 8396 := ⟨rfl, rfl⟩

/-- John 12:23 (Pym 69, 8372). -/
def v1_145 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_145_pair : verseCount .Greek v1_145 = 69 ∧ verseTotal .Greek v1_145 = 8372 := ⟨rfl, rfl⟩

/-- John 12:24 (Pym 100, 9214). -/
def v1_146 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Omicron],
    [.Kappa, .Omicron, .Kappa, .Kappa, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Eta],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v1_146_pair : verseCount .Greek v1_146 = 100 ∧ verseTotal .Greek v1_146 = 9214 := ⟨rfl, rfl⟩

/-- John 12:25 (Pym 94, 18611). -/
def v1_147 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Lambda, .Upsilon, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Mu, .Iota, .Sigma, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_147_pair : verseCount .Greek v1_147 = 94 ∧ verseTotal .Greek v1_147 = 18611 := ⟨rfl, rfl⟩

/-- John 12:26 (Pym 107, 8492). -/
def v1_148 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Nu, .Eta],
    [.Tau, .Iota, .Mu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho]
  ]
theorem v1_148_pair : verseCount .Greek v1_148 = 107 ∧ verseTotal .Greek v1_148 = 8492 := ⟨rfl, rfl⟩

/-- John 12:27 (Pym 90, 13661). -/
def v1_149 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Eta],
    [.Psi, .Upsilon, .Chi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Kappa, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Sigma, .Omega, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu]
  ]
theorem v1_149_pair : verseCount .Greek v1_149 = 90 ∧ verseTotal .Greek v1_149 = 13661 := ⟨rfl, rfl⟩

/-- John 12:28 (Pym 70, 7787). -/
def v1_150 : VerseOf .Greek := [
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Omega, .Nu, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omega]
  ]
theorem v1_150_pair : verseCount .Greek v1_150 = 70 ∧ verseTotal .Greek v1_150 = 7787 := ⟨rfl, rfl⟩

/-- John 12:29 (Pym 78, 7229). -/
def v1_151 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Beta, .Rho, .Omicron, .Nu, .Tau, .Eta, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v1_151_pair : verseCount .Greek v1_151 = 78 ∧ verseTotal .Greek v1_151 = 7229 := ⟨rfl, rfl⟩

/-- John 12:30 (Pym 55, 4814). -/
def v1_152 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_152_pair : verseCount .Greek v1_152 = 55 ∧ verseTotal .Greek v1_152 = 4814 := ⟨rfl, rfl⟩

/-- John 12:31 (Pym 68, 11409). -/
def v1_153 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Kappa, .Rho, .Iota, .Sigma, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Nu, .Upsilon, .Nu],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Beta, .Lambda, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omega]
  ]
theorem v1_153_pair : verseCount .Greek v1_153 = 68 ∧ verseTotal .Greek v1_153 = 11409 := ⟨rfl, rfl⟩

/-- John 12:32 (Pym 43, 7736). -/
def v1_154 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Upsilon, .Psi, .Omega, .Theta, .Omega],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Kappa, .Upsilon, .Sigma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_154_pair : verseCount .Greek v1_154 = 43 ∧ verseTotal .Greek v1_154 = 7736 := ⟨rfl, rfl⟩

/-- John 12:33 (Pym 49, 5198). -/
def v1_155 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v1_155_pair : verseCount .Greek v1_155 = 49 ∧ verseTotal .Greek v1_155 = 5198 := ⟨rfl, rfl⟩

/-- John 12:34 (Pym 147, 22029). -/
def v1_156 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Omicron, .Chi, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon, .Iota],
    [.Upsilon, .Psi, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon]
  ]
theorem v1_156_pair : verseCount .Greek v1_156 = 147 ∧ verseTotal .Greek v1_156 = 22029 := ⟨rfl, rfl⟩

/-- John 12:35 (Pym 138, 17708). -/
def v1_157 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Alpha, .Tau, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_157_pair : verseCount .Greek v1_157 = 138 ∧ verseTotal .Greek v1_157 = 17708 := ⟨rfl, rfl⟩

/-- John 12:36 (Pym 90, 15268). -/
def v1_158 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Phi, .Omega, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Iota, .Omicron, .Iota],
    [.Phi, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Rho, .Upsilon, .Beta, .Eta],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_158_pair : verseCount .Greek v1_158 = 90 ∧ verseTotal .Greek v1_158 = 15268 := ⟨rfl, rfl⟩

/-- John 12:37 (Pym 65, 8385). -/
def v1_159 : VerseOf .Greek := [
    [.Tau, .Omicron, .Sigma, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Iota, .Alpha],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Pi, .Rho, .Omicron, .Sigma, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_159_pair : verseCount .Greek v1_159 = 65 ∧ verseTotal .Greek v1_159 = 8385 := ⟨rfl, rfl⟩

/-- John 12:38 (Pym 99, 12489). -/
def v1_160 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Kappa, .Omicron, .Eta],
    [.Eta, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Beta, .Rho, .Alpha, .Chi, .Iota, .Omega, .Nu],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Alpha, .Lambda, .Upsilon, .Phi, .Theta, .Eta]
  ]
theorem v1_160_pair : verseCount .Greek v1_160 = 99 ∧ verseTotal .Greek v1_160 = 12489 := ⟨rfl, rfl⟩

/-- John 12:39 (Pym 47, 4709). -/
def v1_161 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v1_161_pair : verseCount .Greek v1_161 = 47 ∧ verseTotal .Greek v1_161 = 4709 := ⟨rfl, rfl⟩

/-- John 12:40 (Pym 125, 18899). -/
def v1_162 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Tau, .Upsilon, .Phi, .Lambda, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omega, .Rho, .Omega, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Omicron, .Eta, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Phi, .Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Alpha, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_162_pair : verseCount .Greek v1_162 = 125 ∧ verseTotal .Greek v1_162 = 18899 := ⟨rfl, rfl⟩

/-- John 12:41 (Pym 57, 5466). -/
def v1_163 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Eta, .Sigma, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_163_pair : verseCount .Greek v1_163 = 57 ∧ verseTotal .Greek v1_163 = 5466 := ⟨rfl, rfl⟩

/-- John 12:42 (Pym 108, 15497). -/
def v1_164 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Iota],
    [.Gamma, .Epsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v1_164_pair : verseCount .Greek v1_164 = 108 ∧ verseTotal .Greek v1_164 = 15497 := ⟨rfl, rfl⟩

/-- John 12:43 (Pym 55, 6249). -/
def v1_165 : VerseOf .Greek := [
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Eta, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon]
  ]
theorem v1_165_pair : verseCount .Greek v1_165 = 55 ∧ verseTotal .Greek v1_165 = 6249 := ⟨rfl, rfl⟩

/-- John 12:44 (Pym 74, 7163). -/
def v1_166 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v1_166_pair : verseCount .Greek v1_166 = 74 ∧ verseTotal .Greek v1_166 = 7163 := ⟨rfl, rfl⟩

/-- John 12:45 (Pym 32, 4486). -/
def v1_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v1_167_pair : verseCount .Greek v1_167 = 32 ∧ verseTotal .Greek v1_167 = 4486 := ⟨rfl, rfl⟩

/-- John 12:46 (Pym 63, 7523). -/
def v1_168 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Phi, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Sigma, .Kappa, .Omicron, .Tau, .Iota, .Alpha],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta]
  ]
theorem v1_168_pair : verseCount .Greek v1_168 = 63 ∧ verseTotal .Greek v1_168 = 7523 := ⟨rfl, rfl⟩

/-- John 12:47 (Pym 100, 14056). -/
def v1_169 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Tau, .Omega, .Nu],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Eta],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Omega, .Sigma, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_169_pair : verseCount .Greek v1_169 = 100 ∧ verseTotal .Greek v1_169 = 14056 := ⟨rfl, rfl⟩

/-- John 12:48 (Pym 102, 9906). -/
def v1_170 : VerseOf .Greek := [
    [.Omicron],
    [.Alpha, .Theta, .Epsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Sigma, .Chi, .Alpha, .Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_170_pair : verseCount .Greek v1_170 = 102 ∧ verseTotal .Greek v1_170 = 9906 := ⟨rfl, rfl⟩

/-- John 12:49 (Pym 81, 10032). -/
def v1_171 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Xi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omega]
  ]
theorem v1_171_pair : verseCount .Greek v1_171 = 81 ∧ verseTotal .Greek v1_171 = 10032 := ⟨rfl, rfl⟩

/-- John 12:50 (Pym 78, 11387). -/
def v1_172 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Omega, .Eta],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega]
  ]
theorem v1_172_pair : verseCount .Greek v1_172 = 78 ∧ verseTotal .Greek v1_172 = 11387 := ⟨rfl, rfl⟩

/-- John 13:1 (Pym 143, 20509). -/
def v1_173 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Eta],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_173_pair : verseCount .Greek v1_173 = 143 ∧ verseTotal .Greek v1_173 = 20509 := ⟨rfl, rfl⟩

/-- John 13:2 (Pym 94, 9305). -/
def v1_174 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Upsilon],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Beta, .Omicron, .Lambda, .Omicron, .Upsilon],
    [.Eta, .Delta, .Eta],
    [.Beta, .Epsilon, .Beta, .Lambda, .Eta, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_174_pair : verseCount .Greek v1_174 = 94 ∧ verseTotal .Greek v1_174 = 9305 := ⟨rfl, rfl⟩

/-- John 13:3 (Pym 81, 9154). -/
def v1_175 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_175_pair : verseCount .Greek v1_175 = 81 ∧ verseTotal .Greek v1_175 = 9154 := ⟨rfl, rfl⟩

/-- John 13:4 (Pym 68, 6470). -/
def v1_176 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Pi, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Theta, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Lambda, .Epsilon, .Nu, .Tau, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_176_pair : verseCount .Greek v1_176 = 68 ∧ verseTotal .Greek v1_176 = 6470 := ⟨rfl, rfl⟩

/-- John 13:5 (Pym 96, 12746). -/
def v1_177 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Beta, .Alpha, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Delta, .Omega, .Rho],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Iota, .Pi, .Tau, .Eta, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Nu, .Iota, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Mu, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Lambda, .Epsilon, .Nu, .Tau, .Iota, .Omega],
    [.Omega],
    [.Eta, .Nu],
    [.Delta, .Iota, .Epsilon, .Zeta, .Omega, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_177_pair : verseCount .Greek v1_177 = 96 ∧ verseTotal .Greek v1_177 = 12746 := ⟨rfl, rfl⟩

/-- John 13:6 (Pym 61, 8876). -/
def v1_178 : VerseOf .Greek := [
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Alpha],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Sigma, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Nu, .Iota, .Pi, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v1_178_pair : verseCount .Greek v1_178 = 61 ∧ verseTotal .Greek v1_178 = 8876 := ⟨rfl, rfl⟩

/-- John 13:7 (Pym 64, 8845). -/
def v1_179 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Gamma, .Nu, .Omega, .Sigma, .Eta],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_179_pair : verseCount .Greek v1_179 = 64 ∧ verseTotal .Greek v1_179 = 8845 := ⟨rfl, rfl⟩

/-- John 13:8 (Pym 96, 14203). -/
def v1_180 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Nu, .Iota, .Psi, .Eta, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Nu, .Iota, .Psi, .Omega],
    [.Sigma, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_180_pair : verseCount .Greek v1_180 = 96 ∧ verseTotal .Greek v1_180 = 14203 := ⟨rfl, rfl⟩

/-- John 13:9 (Pym 73, 8620). -/
def v1_181 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu]
  ]
theorem v1_181_pair : verseCount .Greek v1_181 = 73 ∧ verseTotal .Greek v1_181 = 8620 := ⟨rfl, rfl⟩

/-- John 13:10 (Pym 112, 12308). -/
def v1_182 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Lambda, .Epsilon, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Nu, .Iota, .Psi, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal]
  ]
theorem v1_182_pair : verseCount .Greek v1_182 = 112 ∧ verseTotal .Greek v1_182 = 12308 := ⟨rfl, rfl⟩

/-- John 13:11 (Pym 63, 6115). -/
def v1_183 : VerseOf .Greek := [
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_183_pair : verseCount .Greek v1_183 = 63 ∧ verseTotal .Greek v1_183 = 6115 := ⟨rfl, rfl⟩

/-- John 13:12 (Pym 98, 10755). -/
def v1_184 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu, .Iota, .Psi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Epsilon, .Pi, .Epsilon, .Sigma, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_184_pair : verseCount .Greek v1_184 = 98 ∧ verseTotal .Greek v1_184 = 10755 := ⟨rfl, rfl⟩

/-- John 13:13 (Pym 56, 5480). -/
def v1_185 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Gamma, .Alpha, .Rho]
  ]
theorem v1_185_pair : verseCount .Greek v1_185 = 56 ∧ verseTotal .Greek v1_185 = 5480 := ⟨rfl, rfl⟩

/-- John 13:14 (Pym 86, 10625). -/
def v1_186 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu, .Iota, .Psi, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Alpha, .Lambda, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Nu, .Iota, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal]
  ]
theorem v1_186_pair : verseCount .Greek v1_186 = 86 ∧ verseTotal .Greek v1_186 = 10625 := ⟨rfl, rfl⟩

/-- John 13:15 (Pym 57, 5979). -/
def v1_187 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Gamma, .Mu, .Alpha],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon]
  ]
theorem v1_187_pair : verseCount .Greek v1_187 = 57 ∧ verseTotal .Greek v1_187 = 5979 := ⟨rfl, rfl⟩

/-- John 13:16 (Pym 86, 12667). -/
def v1_188 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Omicron, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_188_pair : verseCount .Greek v1_188 = 86 ∧ verseTotal .Greek v1_188 = 12667 := ⟨rfl, rfl⟩

/-- John 13:17 (Pym 38, 3400). -/
def v1_189 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Alpha]
  ]
theorem v1_189_pair : verseCount .Greek v1_189 = 38 ∧ verseTotal .Greek v1_189 = 3400 := ⟨rfl, rfl⟩

/-- John 13:18 (Pym 105, 13641). -/
def v1_190 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Tau, .Rho, .Omega, .Gamma, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Epsilon, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Tau, .Epsilon, .Rho, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_190_pair : verseCount .Greek v1_190 = 105 ∧ verseTotal .Greek v1_190 = 13641 := ⟨rfl, rfl⟩

/-- John 13:19 (Pym 62, 6753). -/
def v1_191 : VerseOf .Greek := [
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_191_pair : verseCount .Greek v1_191 = 62 ∧ verseTotal .Greek v1_191 = 6753 := ⟨rfl, rfl⟩

/-- John 13:20 (Pym 82, 7690). -/
def v1_192 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu],
    [.Alpha, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Mu, .Epsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Omega, .Nu],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v1_192_pair : verseCount .Greek v1_192 = 82 ∧ verseTotal .Greek v1_192 = 7690 := ⟨rfl, rfl⟩

/-- John 13:21 (Pym 96, 12068). -/
def v1_193 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Tau, .Alpha, .Rho, .Alpha, .Chi, .Theta, .Eta],
    [.Tau, .Omega],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Mu, .Epsilon]
  ]
theorem v1_193_pair : verseCount .Greek v1_193 = 96 ∧ verseTotal .Greek v1_193 = 12068 := ⟨rfl, rfl⟩

/-- John 13:22 (Pym 52, 3449). -/
def v1_194 : VerseOf .Greek := [
    [.Epsilon, .Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_194_pair : verseCount .Greek v1_194 = 52 ∧ verseTotal .Greek v1_194 = 3449 := ⟨rfl, rfl⟩

/-- John 13:23 (Pym 64, 9063). -/
def v1_195 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_195_pair : verseCount .Greek v1_195 = 64 ∧ verseTotal .Greek v1_195 = 9063 := ⟨rfl, rfl⟩

/-- John 13:24 (Pym 51, 6731). -/
def v1_196 : VerseOf .Greek := [
    [.Nu, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Upsilon, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Nu],
    [.Epsilon, .Iota, .Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota]
  ]
theorem v1_196_pair : verseCount .Greek v1_196 = 51 ∧ verseTotal .Greek v1_196 = 6731 := ⟨rfl, rfl⟩

/-- John 13:25 (Pym 61, 9191). -/
def v1_197 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Sigma, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_197_pair : verseCount .Greek v1_197 = 61 ∧ verseTotal .Greek v1_197 = 9191 := ⟨rfl, rfl⟩

/-- John 13:26 (Pym 102, 19325). -/
def v1_198 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Beta, .Alpha, .Psi, .Omega],
    [.Tau, .Omicron],
    [.Psi, .Omega, .Mu, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Omega, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Beta, .Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Psi, .Omega, .Mu, .Iota, .Omicron, .Nu],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha],
    [.Sigma, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_198_pair : verseCount .Greek v1_198 = 102 ∧ verseTotal .Greek v1_198 = 19325 := ⟨rfl, rfl⟩

/-- John 13:27 (Pym 84, 9653). -/
def v1_199 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Psi, .Omega, .Mu, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Omicron],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Alpha, .Chi, .Iota, .Omicron, .Nu]
  ]
theorem v1_199_pair : verseCount .Greek v1_199 = 84 ∧ verseTotal .Greek v1_199 = 9653 := ⟨rfl, rfl⟩

/-- John 13:28 (Pym 46, 7289). -/
def v1_200 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_200_pair : verseCount .Greek v1_200 = 46 ∧ verseTotal .Greek v1_200 = 7289 := ⟨rfl, rfl⟩

/-- John 13:29 (Pym 115, 15368). -/
def v1_201 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Delta, .Omicron, .Kappa, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Tau, .Omicron],
    [.Gamma, .Lambda, .Omega, .Sigma, .Sigma, .Omicron, .Kappa, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Chi, .Epsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Omicron, .Rho, .Alpha, .Sigma, .Omicron, .Nu],
    [.Omega, .Nu],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Omicron, .Rho, .Tau, .Eta, .Nu],
    [.Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Tau, .Omega, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota],
    [.Delta, .Omega]
  ]
theorem v1_201_pair : verseCount .Greek v1_201 = 115 ∧ verseTotal .Greek v1_201 = 15368 := ⟨rfl, rfl⟩

/-- John 13:30 (Pym 42, 5561). -/
def v1_202 : VerseOf .Greek := [
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron],
    [.Psi, .Omega, .Mu, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Nu, .Upsilon, .Xi]
  ]
theorem v1_202_pair : verseCount .Greek v1_202 = 42 ∧ verseTotal .Greek v1_202 = 5561 := ⟨rfl, rfl⟩

/-- John 13:31 (Pym 73, 8188). -/
def v1_203 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_203_pair : verseCount .Greek v1_203 = 73 ∧ verseTotal .Greek v1_203 = 8188 := ⟨rfl, rfl⟩

/-- John 13:32 (Pym 67, 7610). -/
def v1_204 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_204_pair : verseCount .Greek v1_204 = 67 ∧ verseTotal .Greek v1_204 = 7610 := ⟨rfl, rfl⟩

/-- John 13:33 (Pym 112, 12684). -/
def v1_205 : VerseOf .Greek := [
    [.Tau, .Epsilon, .Kappa, .Nu, .Iota, .Alpha],
    [.Epsilon, .Tau, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v1_205_pair : verseCount .Greek v1_205 = 112 ∧ verseTotal .Greek v1_205 = 12684 := ⟨rfl, rfl⟩

/-- John 13:34 (Pym 83, 7120). -/
def v1_206 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Nu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_206_pair : verseCount .Greek v1_206 = 83 ∧ verseTotal .Greek v1_206 = 7120 := ⟨rfl, rfl⟩

/-- John 13:35 (Pym 64, 6980). -/
def v1_207 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Gamma, .Nu, .Omega, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_207_pair : verseCount .Greek v1_207 = 64 ∧ verseTotal .Greek v1_207 = 6980 := ⟨rfl, rfl⟩

/-- John 13:36 (Pym 105, 12950). -/
def v1_208 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Upsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu]
  ]
theorem v1_208_pair : verseCount .Greek v1_208 = 105 ∧ verseTotal .Greek v1_208 = 12950 := ⟨rfl, rfl⟩

/-- John 13:37 (Pym 75, 10623). -/
def v1_209 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Eta, .Sigma, .Alpha, .Iota],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Omega]
  ]
theorem v1_209_pair : verseCount .Greek v1_209 = 75 ∧ verseTotal .Greek v1_209 = 10623 := ⟨rfl, rfl⟩

/-- John 13:38 (Pym 91, 13006). -/
def v1_210 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Theta, .Eta, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Phi, .Omega, .Nu, .Eta, .Sigma, .Eta],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Rho, .Nu, .Eta, .Sigma, .Eta],
    [.Mu, .Epsilon],
    [.Tau, .Rho, .Iota, .SigmaFinal]
  ]
theorem v1_210_pair : verseCount .Greek v1_210 = 91 ∧ verseTotal .Greek v1_210 = 13006 := ⟨rfl, rfl⟩

/-- John 14:1 (Pym 60, 6973). -/
def v1_211 : VerseOf .Greek := [
    [.Mu, .Eta],
    [.Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_211_pair : verseCount .Greek v1_211 = 60 ∧ verseTotal .Greek v1_211 = 6973 := ⟨rfl, rfl⟩

/-- John 14:2 (Pym 84, 6873). -/
def v1_212 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Omicron, .Iota, .Kappa, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_212_pair : verseCount .Greek v1_212 = 84 ∧ verseTotal .Greek v1_212 = 6873 := ⟨rfl, rfl⟩

/-- John 14:3 (Pym 100, 10697). -/
def v1_213 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Omega],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Eta, .Mu, .Psi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Tau, .Epsilon]
  ]
theorem v1_213_pair : verseCount .Greek v1_213 = 100 ∧ verseTotal .Greek v1_213 = 10697 := ⟨rfl, rfl⟩

/-- John 14:4 (Pym 28, 3685). -/
def v1_214 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Omicron, .Iota, .Delta, .Alpha, .Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu]
  ]
theorem v1_214_pair : verseCount .Greek v1_214 = 28 ∧ verseTotal .Greek v1_214 = 3685 := ⟨rfl, rfl⟩

/-- John 14:5 (Pym 64, 7285). -/
def v1_215 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Theta, .Omega, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v1_215_pair : verseCount .Greek v1_215 = 64 ∧ verseTotal .Greek v1_215 = 7285 := ⟨rfl, rfl⟩

/-- John 14:6 (Pym 82, 8353). -/
def v1_216 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Omicron, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Zeta, .Omega, .Eta],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Delta, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_216_pair : verseCount .Greek v1_216 = 82 ∧ verseTotal .Greek v1_216 = 8353 := ⟨rfl, rfl⟩

/-- John 14:7 (Pym 72, 7879). -/
def v1_217 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Nu],
    [.Eta, .Delta, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_217_pair : verseCount .Greek v1_217 = 72 ∧ verseTotal .Greek v1_217 = 7879 := ⟨rfl, rfl⟩

/-- John 14:8 (Pym 53, 4558). -/
def v1_218 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Omicron, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Kappa, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu]
  ]
theorem v1_218_pair : verseCount .Greek v1_218 = 53 ∧ verseTotal .Greek v1_218 = 4558 := ⟨rfl, rfl⟩

/-- John 14:9 (Pym 118, 17122). -/
def v1_219 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Sigma, .Omicron, .Upsilon, .Tau, .Omega],
    [.Chi, .Rho, .Omicron, .Nu, .Omega],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Phi, .Iota, .Lambda, .Iota, .Pi, .Pi, .Epsilon],
    [.Omicron],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Xi, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_219_pair : verseCount .Greek v1_219 = 118 ∧ verseTotal .Greek v1_219 = 17122 := ⟨rfl, rfl⟩

/-- John 14:10 (Pym 116, 14824). -/
def v1_220 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Pi],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_220_pair : verseCount .Greek v1_220 = 116 ∧ verseTotal .Greek v1_220 = 14824 := ⟨rfl, rfl⟩

/-- John 14:11 (Pym 70, 7533). -/
def v1_221 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_221_pair : verseCount .Greek v1_221 = 70 ∧ verseTotal .Greek v1_221 = 7533 := ⟨rfl, rfl⟩

/-- John 14:12 (Pym 111, 12492). -/
def v1_222 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v1_222_pair : verseCount .Greek v1_222 = 111 ∧ verseTotal .Greek v1_222 = 12492 := ⟨rfl, rfl⟩

/-- John 14:13 (Pym 64, 9145). -/
def v1_223 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Upsilon, .Iota, .Omega]
  ]
theorem v1_223_pair : verseCount .Greek v1_223 = 64 ∧ verseTotal .Greek v1_223 = 9145 := ⟨rfl, rfl⟩

/-- John 14:14 (Pym 38, 5425). -/
def v1_224 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega]
  ]
theorem v1_224_pair : verseCount .Greek v1_224 = 38 ∧ verseTotal .Greek v1_224 = 5425 := ⟨rfl, rfl⟩

/-- John 14:15 (Pym 37, 3322). -/
def v1_225 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_225_pair : verseCount .Greek v1_225 = 37 ∧ verseTotal .Greek v1_225 = 3322 := ⟨rfl, rfl⟩

/-- John 14:16 (Pym 69, 9245). -/
def v1_226 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .Nu],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Alpha]
  ]
theorem v1_226_pair : verseCount .Greek v1_226 = 69 ∧ verseTotal .Greek v1_226 = 9245 := ⟨rfl, rfl⟩

/-- John 14:17 (Pym 116, 13011). -/
def v1_227 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota]
  ]
theorem v1_227_pair : verseCount .Greek v1_227 = 116 ∧ verseTotal .Greek v1_227 = 13011 := ⟨rfl, rfl⟩

/-- John 14:18 (Pym 35, 5948). -/
def v1_228 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Phi, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Rho, .Phi, .Alpha, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_228_pair : verseCount .Greek v1_228 = 35 ∧ verseTotal .Greek v1_228 = 5948 := ⟨rfl, rfl⟩

/-- John 14:19 (Pym 72, 8234). -/
def v1_229 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Zeta, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Zeta, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_229_pair : verseCount .Greek v1_229 = 72 ∧ verseTotal .Greek v1_229 = 8234 := ⟨rfl, rfl⟩

/-- John 14:20 (Pym 70, 8131). -/
def v1_230 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Gamma, .Nu, .Omega, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_230_pair : verseCount .Greek v1_230 = 70 ∧ verseTotal .Greek v1_230 = 8131 := ⟨rfl, rfl⟩

/-- John 14:21 (Pym 128, 18366). -/
def v1_231 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_231_pair : verseCount .Greek v1_231 = 128 ∧ verseTotal .Greek v1_231 = 18366 := ⟨rfl, rfl⟩

/-- John 14:22 (Pym 88, 11912). -/
def v1_232 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Chi],
    [.Omicron],
    [.Iota, .Sigma, .Kappa, .Alpha, .Rho, .Iota, .Omega, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Tau, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Omicron, .Nu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Iota, .Zeta, .Epsilon, .Iota, .Nu],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Chi, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega]
  ]
theorem v1_232_pair : verseCount .Greek v1_232 = 88 ∧ verseTotal .Greek v1_232 = 11912 := ⟨rfl, rfl⟩

/-- John 14:23 (Pym 129, 12004). -/
def v1_233 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Iota, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha],
    [.Mu, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Nu, .Eta, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v1_233_pair : verseCount .Greek v1_233 = 129 ∧ verseTotal .Greek v1_233 = 12004 := ⟨rfl, rfl⟩

/-- John 14:24 (Pym 85, 10083). -/
def v1_234 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal]
  ]
theorem v1_234_pair : verseCount .Greek v1_234 = 85 ∧ verseTotal .Greek v1_234 = 10083 := ⟨rfl, rfl⟩

/-- John 14:25 (Pym 29, 3253). -/
def v1_235 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu]
  ]
theorem v1_235_pair : verseCount .Greek v1_235 = 29 ∧ verseTotal .Greek v1_235 = 3253 := ⟨rfl, rfl⟩

/-- John 14:26 (Pym 109, 10224). -/
def v1_236 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Epsilon, .Mu, .Psi, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Xi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron, .Mu, .Nu, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_236_pair : verseCount .Greek v1_236 = 109 ∧ verseTotal .Greek v1_236 = 10224 := ⟨rfl, rfl⟩

/-- John 14:27 (Pym 110, 13299). -/
def v1_237 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Alpha, .Phi, .Iota, .Eta, .Mu, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Iota, .Delta, .Omega, .Mu, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Eta],
    [.Tau, .Alpha, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Omega],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Mu, .Eta, .Delta, .Epsilon],
    [.Delta, .Epsilon, .Iota, .Lambda, .Iota, .Alpha, .Tau, .Omega]
  ]
theorem v1_237_pair : verseCount .Greek v1_237 = 110 ∧ verseTotal .Greek v1_237 = 13299 := ⟨rfl, rfl⟩

/-- John 14:28 (Pym 114, 13106). -/
def v1_238 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Epsilon, .Chi, .Alpha, .Rho, .Eta, .Tau, .Epsilon],
    [.Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_238_pair : verseCount .Greek v1_238 = 114 ∧ verseTotal .Greek v1_238 = 13106 := ⟨rfl, rfl⟩

/-- John 14:29 (Pym 52, 4065). -/
def v1_239 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Rho, .Iota, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Tau, .Alpha, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Eta, .Tau, .Epsilon]
  ]
theorem v1_239_pair : verseCount .Greek v1_239 = 52 ∧ verseTotal .Greek v1_239 = 4065 := ⟨rfl, rfl⟩

/-- John 14:30 (Pym 70, 9595). -/
def v1_240 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omega],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v1_240_pair : verseCount .Greek v1_240 = 70 ∧ verseTotal .Greek v1_240 = 9595 := ⟨rfl, rfl⟩

/-- John 14:31 (Pym 92, 11128). -/
def v1_241 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Gamma, .Alpha, .Pi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .Tau, .Omicron],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Gamma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu]
  ]
theorem v1_241_pair : verseCount .Greek v1_241 = 92 ∧ verseTotal .Greek v1_241 = 11128 := ⟨rfl, rfl⟩

/-- John 15:1 (Pym 48, 4347). -/
def v1_242 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron],
    [.Gamma, .Epsilon, .Omega, .Rho, .Gamma, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_242_pair : verseCount .Greek v1_242 = 48 ∧ verseTotal .Greek v1_242 = 4347 := ⟨rfl, rfl⟩

/-- John 15:2 (Pym 87, 6147). -/
def v1_243 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu],
    [.Kappa, .Lambda, .Eta, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha],
    [.Phi, .Epsilon, .Rho, .Eta]
  ]
theorem v1_243_pair : verseCount .Greek v1_243 = 87 ∧ verseTotal .Greek v1_243 = 6147 := ⟨rfl, rfl⟩

/-- John 15:3 (Pym 44, 2799). -/
def v1_244 : VerseOf .Greek := [
    [.Eta, .Delta, .Eta],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Alpha, .Rho, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Omicron, .Nu],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_244_pair : verseCount .Greek v1_244 = 44 ∧ verseTotal .Greek v1_244 = 2799 := ⟨rfl, rfl⟩

/-- John 15:4 (Pym 114, 12495). -/
def v1_245 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Lambda, .Eta, .Mu, .Alpha],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu, .Eta, .Tau, .Epsilon]
  ]
theorem v1_245_pair : verseCount .Greek v1_245 = 114 ∧ verseTotal .Greek v1_245 = 12495 := ⟨rfl, rfl⟩

/-- John 15:5 (Pym 104, 13347). -/
def v1_246 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Eta],
    [.Alpha, .Mu, .Pi, .Epsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Kappa, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Omicron],
    [.Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Omega, .Rho, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v1_246_pair : verseCount .Greek v1_246 = 104 ∧ verseTotal .Greek v1_246 = 13347 := ⟨rfl, rfl⟩

/-- John 15:6 (Pym 94, 8049). -/
def v1_247 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Mu, .Epsilon, .Nu, .Eta],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Beta, .Lambda, .Eta, .Theta, .Eta],
    [.Epsilon, .Xi, .Omega],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Lambda, .Eta, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Rho, .Alpha, .Nu, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_247_pair : verseCount .Greek v1_247 = 94 ∧ verseTotal .Greek v1_247 = 8049 := ⟨rfl, rfl⟩

/-- John 15:7 (Pym 76, 4944). -/
def v1_248 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Omicron],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Eta, .Tau, .Epsilon],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_248_pair : verseCount .Greek v1_248 = 76 ∧ verseTotal .Greek v1_248 = 4944 := ⟨rfl, rfl⟩

/-- John 15:8 (Pym 65, 6086). -/
def v1_249 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Upsilon, .Nu],
    [.Phi, .Epsilon, .Rho, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Theta, .Epsilon],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota]
  ]
theorem v1_249_pair : verseCount .Greek v1_249 = 65 ∧ verseTotal .Greek v1_249 = 6086 := ⟨rfl, rfl⟩

/-- John 15:9 (Pym 57, 4983). -/
def v1_250 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Epsilon, .Nu],
    [.Mu, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha],
    [.Mu, .Epsilon, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Tau, .Eta],
    [.Epsilon, .Mu, .Eta]
  ]
theorem v1_250_pair : verseCount .Greek v1_250 = 57 ∧ verseTotal .Greek v1_250 = 4983 := ⟨rfl, rfl⟩

/-- John 15:10 (Pym 102, 12354). -/
def v1_251 : VerseOf .Greek := [
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Nu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta]
  ]
theorem v1_251_pair : verseCount .Greek v1_251 = 102 ∧ verseTotal .Greek v1_251 = 12354 := ⟨rfl, rfl⟩

/-- John 15:11 (Pym 55, 6088). -/
def v1_252 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v1_252_pair : verseCount .Greek v1_252 = 55 ∧ verseTotal .Greek v1_252 = 6088 := ⟨rfl, rfl⟩

/-- John 15:12 (Pym 54, 4999). -/
def v1_253 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Epsilon, .Nu, .Tau, .Omicron, .Lambda, .Eta],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_253_pair : verseCount .Greek v1_253 = 54 ∧ verseTotal .Greek v1_253 = 4999 := ⟨rfl, rfl⟩

/-- John 15:13 (Pym 67, 11015). -/
def v1_254 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Psi, .Upsilon, .Chi, .Eta, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Theta, .Eta],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omega, .Nu],
    [.Phi, .Iota, .Lambda, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_254_pair : verseCount .Greek v1_254 = 67 ∧ verseTotal .Greek v1_254 = 11015 := ⟨rfl, rfl⟩

/-- John 15:14 (Pym 44, 4674). -/
def v1_255 : VerseOf .Greek := [
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Epsilon, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Tau, .Epsilon],
    [.Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_255_pair : verseCount .Greek v1_255 = 44 ∧ verseTotal .Greek v1_255 = 4674 := ⟨rfl, rfl⟩

/-- John 15:15 (Pym 119, 15235). -/
def v1_256 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Rho, .Eta, .Kappa, .Alpha],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Alpha],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_256_pair : verseCount .Greek v1_256 = 119 ∧ verseTotal .Greek v1_256 = 15235 := ⟨rfl, rfl⟩

/-- John 15:16 (Pym 145, 15128). -/
def v1_257 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Chi],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .Nu],
    [.Phi, .Epsilon, .Rho, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Alpha, .Rho, .Pi, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Nu, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Tau, .Iota],
    [.Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Delta, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_257_pair : verseCount .Greek v1_257 = 145 ∧ verseTotal .Greek v1_257 = 15128 := ⟨rfl, rfl⟩

/-- John 15:17 (Pym 37, 3264). -/
def v1_258 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Lambda, .Lambda, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Gamma, .Alpha, .Pi, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v1_258_pair : verseCount .Greek v1_258 = 37 ∧ verseTotal .Greek v1_258 = 3264 := ⟨rfl, rfl⟩

/-- John 15:18 (Pym 52, 6482). -/
def v1_259 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Mu, .Iota, .Sigma, .Eta, .Kappa, .Epsilon, .Nu]
  ]
theorem v1_259_pair : verseCount .Greek v1_259 = 52 ∧ verseTotal .Greek v1_259 = 6482 := ⟨rfl, rfl⟩

/-- John 15:19 (Pym 116, 12802). -/
def v1_260 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Eta, .Tau, .Epsilon],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Alpha, .Nu],
    [.Tau, .Omicron],
    [.Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Epsilon, .Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Epsilon, .Xi, .Alpha, .Mu, .Eta, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal]
  ]
theorem v1_260_pair : verseCount .Greek v1_260 = 116 ∧ verseTotal .Greek v1_260 = 12802 := ⟨rfl, rfl⟩

/-- John 15:20 (Pym 140, 17869). -/
def v1_261 : VerseOf .Greek := [
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Epsilon, .Delta, .Iota, .Omega, .Xi, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Omega, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Tau, .Eta, .Rho, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu]
  ]
theorem v1_261_pair : verseCount .Greek v1_261 = 140 ∧ verseTotal .Greek v1_261 = 17869 := ⟨rfl, rfl⟩

/-- John 15:21 (Pym 70, 7433). -/
def v1_262 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon]
  ]
theorem v1_262_pair : verseCount .Greek v1_262 = 70 ∧ verseTotal .Greek v1_262 = 7433 := ⟨rfl, rfl⟩

/-- John 15:22 (Pym 86, 9698). -/
def v1_263 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Omicron, .Sigma, .Alpha, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_263_pair : verseCount .Greek v1_263 = 86 ∧ verseTotal .Greek v1_263 = 9698 := ⟨rfl, rfl⟩

/-- John 15:23 (Pym 29, 2933). -/
def v1_264 : VerseOf .Greek := [
    [.Omicron],
    [.Epsilon, .Mu, .Epsilon],
    [.Mu, .Iota, .Sigma, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Mu, .Iota, .Sigma, .Epsilon, .Iota]
  ]
theorem v1_264_pair : verseCount .Greek v1_264 = 29 ∧ verseTotal .Greek v1_264 = 2933 := ⟨rfl, rfl⟩

/-- John 15:24 (Pym 115, 9132). -/
def v1_265 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Omicron, .Sigma, .Alpha, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Omega, .Rho, .Alpha, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Mu, .Iota, .Sigma, .Eta, .Kappa, .Alpha, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_265_pair : verseCount .Greek v1_265 = 115 ∧ verseTotal .Greek v1_265 = 9132 := ⟨rfl, rfl⟩

/-- John 15:25 (Pym 63, 7752). -/
def v1_266 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Nu, .Omicron, .Mu, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon],
    [.Delta, .Omega, .Rho, .Epsilon, .Alpha, .Nu]
  ]
theorem v1_266_pair : verseCount .Greek v1_266 = 63 ∧ verseTotal .Greek v1_266 = 7752 := ⟨rfl, rfl⟩

/-- John 15:26 (Pym 115, 12830). -/
def v1_267 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_267_pair : verseCount .Greek v1_267 = 115 ∧ verseTotal .Greek v1_267 = 12830 := ⟨rfl, rfl⟩

/-- John 15:27 (Pym 41, 4696). -/
def v1_268 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Epsilon]
  ]
theorem v1_268_pair : verseCount .Greek v1_268 = 41 ∧ verseTotal .Greek v1_268 = 4696 := ⟨rfl, rfl⟩

/-- John 16:1 (Pym 35, 2574). -/
def v1_269 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Sigma, .Kappa, .Alpha, .Nu, .Delta, .Alpha, .Lambda, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon]
  ]
theorem v1_269_pair : verseCount .Greek v1_269 = 35 ∧ verseTotal .Greek v1_269 = 2574 := ⟨rfl, rfl⟩

/-- John 16:2 (Pym 88, 11463). -/
def v1_270 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Epsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega]
  ]
theorem v1_270_pair : verseCount .Greek v1_270 = 88 ∧ verseTotal .Greek v1_270 = 11463 := ⟨rfl, rfl⟩

/-- John 16:3 (Pym 47, 5546). -/
def v1_271 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v1_271_pair : verseCount .Greek v1_271 = 47 ∧ verseTotal .Greek v1_271 = 5546 := ⟨rfl, rfl⟩

/-- John 16:4 (Pym 112, 14133). -/
def v1_272 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Eta, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Theta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta, .Mu, .Eta, .Nu]
  ]
theorem v1_272_pair : verseCount .Greek v1_272 = 112 ∧ verseTotal .Greek v1_272 = 14133 := ⟨rfl, rfl⟩

/-- John 16:5 (Pym 59, 8460). -/
def v1_273 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Mu, .Psi, .Alpha, .Nu, .Tau, .Alpha],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha],
    [.Mu, .Epsilon],
    [.Pi, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_273_pair : verseCount .Greek v1_273 = 59 ∧ verseTotal .Greek v1_273 = 8460 := ⟨rfl, rfl⟩

/-- John 16:6 (Pym 52, 5606). -/
def v1_274 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Eta],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Kappa, .Epsilon, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha, .Nu]
  ]
theorem v1_274_pair : verseCount .Greek v1_274 = 52 ∧ verseTotal .Greek v1_274 = 5606 := ⟨rfl, rfl⟩

/-- John 16:7 (Pym 120, 14973). -/
def v1_275 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega],
    [.Epsilon, .Alpha, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Eta],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Theta, .Omega],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Lambda, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Omega],
    [.Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v1_275_pair : verseCount .Greek v1_275 = 120 ∧ verseTotal .Greek v1_275 = 14973 := ⟨rfl, rfl⟩

/-- John 16:8 (Pym 75, 5881). -/
def v1_276 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Xi, .Epsilon, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_276_pair : verseCount .Greek v1_276 = 75 ∧ verseTotal .Greek v1_276 = 5881 := ⟨rfl, rfl⟩

/-- John 16:9 (Pym 37, 3783). -/
def v1_277 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v1_277_pair : verseCount .Greek v1_277 = 37 ∧ verseTotal .Greek v1_277 = 3783 := ⟨rfl, rfl⟩

/-- John 16:10 (Pym 57, 6313). -/
def v1_278 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v1_278_pair : verseCount .Greek v1_278 = 57 ∧ verseTotal .Greek v1_278 = 6313 := ⟨rfl, rfl⟩

/-- John 16:11 (Pym 45, 7116). -/
def v1_279 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v1_279_pair : verseCount .Greek v1_279 = 45 ∧ verseTotal .Greek v1_279 = 7116 := ⟨rfl, rfl⟩

/-- John 16:12 (Pym 46, 4721). -/
def v1_280 : VerseOf .Greek := [
    [.Epsilon, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Chi, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Rho, .Tau, .Iota]
  ]
theorem v1_280_pair : verseCount .Greek v1_280 = 46 ∧ verseTotal .Greek v1_280 = 4721 := ⟨rfl, rfl⟩

/-- John 16:13 (Pym 129, 9893). -/
def v1_281 : VerseOf .Greek := [
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Lambda, .Theta, .Eta],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Delta, .Eta, .Gamma, .Eta, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Phi],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Sigma, .Alpha],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_281_pair : verseCount .Greek v1_281 = 129 ∧ verseTotal .Greek v1_281 = 9893 := ⟨rfl, rfl⟩

/-- John 16:14 (Pym 53, 4183). -/
def v1_282 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_282_pair : verseCount .Greek v1_282 = 53 ∧ verseTotal .Greek v1_282 = 4183 := ⟨rfl, rfl⟩

/-- John 16:15 (Pym 75, 6331). -/
def v1_283 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Epsilon, .Mu, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Mu, .Beta, .Alpha, .Nu, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_283_pair : verseCount .Greek v1_283 = 75 ∧ verseTotal .Greek v1_283 = 6331 := ⟨rfl, rfl⟩

/-- John 16:16 (Pym 50, 3962). -/
def v1_284 : VerseOf .Greek := [
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v1_284_pair : verseCount .Greek v1_284 = 50 ∧ verseTotal .Greek v1_284 = 3962 := ⟨rfl, rfl⟩

/-- John 16:17 (Pym 129, 14364). -/
def v1_285 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_285_pair : verseCount .Greek v1_285 = 129 ∧ verseTotal .Greek v1_285 = 14364 := ⟨rfl, rfl⟩

/-- John 16:18 (Pym 50, 4167). -/
def v1_286 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota]
  ]
theorem v1_286_pair : verseCount .Greek v1_286 = 50 ∧ verseTotal .Greek v1_286 = 4167 := ⟨rfl, rfl⟩

/-- John 16:19 (Pym 125, 13423). -/
def v1_287 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Theta, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Mu, .Iota, .Kappa, .Rho, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Mu, .Epsilon]
  ]
theorem v1_287_pair : verseCount .Greek v1_287 = 125 ∧ verseTotal .Greek v1_287 = 13423 := ⟨rfl, rfl⟩

/-- John 16:20 (Pym 107, 11187). -/
def v1_288 : VerseOf .Greek := [
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Rho, .Eta, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Lambda, .Upsilon, .Pi, .Eta, .Theta, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Eta],
    [.Lambda, .Upsilon, .Pi, .Eta],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v1_288_pair : verseCount .Greek v1_288 = 107 ∧ verseTotal .Greek v1_288 = 11187 := ⟨rfl, rfl⟩

/-- John 16:21 (Pym 130, 14148). -/
def v1_289 : VerseOf .Greek := [
    [.Eta],
    [.Gamma, .Upsilon, .Nu, .Eta],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Tau, .Iota, .Kappa, .Tau, .Eta],
    [.Lambda, .Upsilon, .Pi, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Nu, .Eta, .Sigma, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Mu, .Nu, .Eta, .Mu, .Omicron, .Nu, .Epsilon, .Upsilon, .Epsilon, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Lambda, .Iota, .Psi, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Theta, .Eta],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_289_pair : verseCount .Greek v1_289 = 130 ∧ verseTotal .Greek v1_289 = 14148 := ⟨rfl, rfl⟩

/-- John 16:22 (Pym 99, 12723). -/
def v1_290 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Nu, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Lambda, .Upsilon, .Pi, .Eta, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Psi, .Omicron, .Mu, .Alpha, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Rho, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Kappa, .Alpha, .Rho, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon, .Iota],
    [.Alpha, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_290_pair : verseCount .Greek v1_290 = 99 ∧ verseTotal .Greek v1_290 = 12723 := ⟨rfl, rfl⟩

/-- John 16:23 (Pym 98, 10799). -/
def v1_291 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Mu, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Alpha, .Mu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Eta, .Tau, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Delta, .Omega, .Sigma, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v1_291_pair : verseCount .Greek v1_291 = 98 ∧ verseTotal .Greek v1_291 = 10799 := ⟨rfl, rfl⟩

/-- John 16:24 (Pym 78, 10397). -/
def v1_292 : VerseOf .Greek := [
    [.Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Tau, .Eta, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Eta, .Mu, .Psi, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Chi, .Alpha, .Rho, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta]
  ]
theorem v1_292_pair : verseCount .Greek v1_292 = 78 ∧ verseTotal .Greek v1_292 = 10397 := ⟨rfl, rfl⟩

/-- John 16:25 (Pym 107, 11153). -/
def v1_293 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Mu, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu]
  ]
theorem v1_293_pair : verseCount .Greek v1_293 = 107 ∧ verseTotal .Greek v1_293 = 11153 := ⟨rfl, rfl⟩

/-- John 16:26 (Pym 81, 11191). -/
def v1_294 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta],
    [.Tau, .Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Tau, .Eta, .Sigma, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_294_pair : verseCount .Greek v1_294 = 81 ∧ verseTotal .Greek v1_294 = 11191 := ⟨rfl, rfl⟩

/-- John 16:27 (Pym 83, 9167). -/
def v1_295 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Phi, .Iota, .Lambda, .Epsilon, .Iota],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Pi, .Epsilon, .Phi, .Iota, .Lambda, .Eta, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Kappa, .Alpha, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu]
  ]
theorem v1_295_pair : verseCount .Greek v1_295 = 83 ∧ verseTotal .Greek v1_295 = 9167 := ⟨rfl, rfl⟩

/-- John 16:28 (Pym 85, 7151). -/
def v1_296 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Alpha, .Phi, .Iota, .Eta, .Mu, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v1_296_pair : verseCount .Greek v1_296 = 85 ∧ verseTotal .Greek v1_296 = 7151 := ⟨rfl, rfl⟩

/-- John 16:29 (Pym 70, 4964). -/
def v1_297 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Iota, .Delta, .Epsilon],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Omicron, .Iota, .Mu, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_297_pair : verseCount .Greek v1_297 = 70 ∧ verseTotal .Greek v1_297 = 4964 := ⟨rfl, rfl⟩

/-- John 16:30 (Pym 86, 10263). -/
def v1_298 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Iota, .Delta, .Alpha, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .SigmaFinal]
  ]
theorem v1_298_pair : verseCount .Greek v1_298 = 86 ∧ verseTotal .Greek v1_298 = 10263 := ⟨rfl, rfl⟩

/-- John 16:31 (Pym 33, 3818). -/
def v1_299 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Tau, .Epsilon]
  ]
theorem v1_299_pair : verseCount .Greek v1_299 = 33 ∧ verseTotal .Greek v1_299 = 3818 := ⟨rfl, rfl⟩

/-- John 16:32 (Pym 105, 9914). -/
def v1_300 : VerseOf .Greek := [
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omega, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Kappa, .Omicron, .Rho, .Pi, .Iota, .Sigma, .Theta, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Kappa, .Alpha, .Mu, .Epsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Phi, .Eta, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_300_pair : verseCount .Greek v1_300 = 105 ∧ verseTotal .Greek v1_300 = 9914 := ⟨rfl, rfl⟩

/-- John 16:33 (Pym 90, 9560). -/
def v1_301 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .Nu],
    [.Epsilon, .Chi, .Eta, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Theta, .Lambda, .Iota, .Psi, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Nu, .Epsilon, .Nu, .Iota, .Kappa, .Eta, .Kappa, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_301_pair : verseCount .Greek v1_301 = 90 ∧ verseTotal .Greek v1_301 = 9560 := ⟨rfl, rfl⟩

/-- John 17:1 (Pym 114, 12990). -/
def v1_302 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Eta],
    [.Omega, .Rho, .Alpha],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Epsilon]
  ]
theorem v1_302_pair : verseCount .Greek v1_302 = 114 ∧ verseTotal .Greek v1_302 = 12990 := ⟨rfl, rfl⟩

/-- John 17:2 (Pym 73, 12083). -/
def v1_303 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Sigma, .Alpha, .Rho, .Kappa, .Omicron, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Delta, .Omega, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Zeta, .Omega, .Eta, .Nu],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .Nu]
  ]
theorem v1_303_pair : verseCount .Greek v1_303 = 73 ∧ verseTotal .Greek v1_303 = 12083 := ⟨rfl, rfl⟩

/-- John 17:3 (Pym 84, 9719). -/
def v1_304 : VerseOf .Greek := [
    [.Alpha, .Upsilon, .Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Eta],
    [.Alpha, .Iota, .Omega, .Nu, .Iota, .Omicron, .SigmaFinal],
    [.Zeta, .Omega, .Eta],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omega, .Sigma, .Iota],
    [.Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v1_304_pair : verseCount .Greek v1_304 = 84 ∧ verseTotal .Greek v1_304 = 9719 := ⟨rfl, rfl⟩

/-- John 17:4 (Pym 57, 6770). -/
def v1_305 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Gamma, .Eta, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Rho, .Gamma, .Omicron, .Nu],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Sigma, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega]
  ]
theorem v1_305_pair : verseCount .Greek v1_305 = 57 ∧ verseTotal .Greek v1_305 = 6770 := ⟨rfl, rfl⟩

/-- John 17:5 (Pym 71, 7626). -/
def v1_306 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Sigma, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Sigma, .Upsilon],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Eta],
    [.Delta, .Omicron, .Xi, .Eta],
    [.Eta],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v1_306_pair : verseCount .Greek v1_306 = 71 ∧ verseTotal .Greek v1_306 = 7626 := ⟨rfl, rfl⟩

/-- John 17:6 (Pym 102, 13465). -/
def v1_307 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Alpha, .Nu, .Epsilon, .Rho, .Omega, .Sigma, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Iota],
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Mu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Tau, .Eta, .Rho, .Eta, .Kappa, .Alpha, .Nu]
  ]
theorem v1_307_pair : verseCount .Greek v1_307 = 102 ∧ verseTotal .Greek v1_307 = 13465 := ⟨rfl, rfl⟩

/-- John 17:7 (Pym 43, 4793). -/
def v1_308 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Gamma, .Nu, .Omega, .Kappa, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Omicron, .Sigma, .Alpha],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_308_pair : verseCount .Greek v1_308 = 43 ∧ verseTotal .Greek v1_308 = 4793 := ⟨rfl, rfl⟩

/-- John 17:8 (Pym 110, 11858). -/
def v1_309 : VerseOf .Greek := [
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha],
    [.Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_309_pair : verseCount .Greek v1_309 = 110 ∧ verseTotal .Greek v1_309 = 11858 := ⟨rfl, rfl⟩

/-- John 17:9 (Pym 68, 11995). -/
def v1_310 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu]
  ]
theorem v1_310_pair : verseCount .Greek v1_310 = 68 ∧ verseTotal .Greek v1_310 = 11995 := ⟨rfl, rfl⟩

/-- John 17:10 (Pym 51, 3617). -/
def v1_311 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Sigma, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Alpha],
    [.Epsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Delta, .Omicron, .Xi, .Alpha, .Sigma, .Mu, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_311_pair : verseCount .Greek v1_311 = 51 ∧ verseTotal .Greek v1_311 = 3617 := ⟨rfl, rfl⟩

/-- John 17:11 (Pym 127, 18264). -/
def v1_312 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Kappa, .Epsilon, .Tau, .Iota],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Alpha, .Gamma, .Iota, .Epsilon],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_312_pair : verseCount .Greek v1_312 = 127 ∧ verseTotal .Greek v1_312 = 18264 := ⟨rfl, rfl⟩

/-- John 17:12 (Pym 125, 18623). -/
def v1_313 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Eta, .Mu, .Eta, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Tau, .Eta, .Rho, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Omega],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Upsilon, .Lambda, .Alpha, .Xi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta]
  ]
theorem v1_313_pair : verseCount .Greek v1_313 = 125 ∧ verseTotal .Greek v1_313 = 18623 := ⟨rfl, rfl⟩

/-- John 17:13 (Pym 84, 11763). -/
def v1_314 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Chi, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Chi, .Alpha, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Pi, .Epsilon, .Pi, .Lambda, .Eta, .Rho, .Omega, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_314_pair : verseCount .Greek v1_314 = 84 ∧ verseTotal .Greek v1_314 = 11763 := ⟨rfl, rfl⟩

/-- John 17:14 (Pym 98, 13254). -/
def v1_315 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Iota, .Sigma, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_315_pair : verseCount .Greek v1_315 = 98 ∧ verseTotal .Greek v1_315 = 13254 := ⟨rfl, rfl⟩

/-- John 17:15 (Pym 63, 9721). -/
def v1_316 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Alpha, .Rho, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Eta, .Rho, .Eta, .Sigma, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Upsilon]
  ]
theorem v1_316_pair : verseCount .Greek v1_316 = 63 ∧ verseTotal .Greek v1_316 = 9721 := ⟨rfl, rfl⟩

/-- John 17:16 (Pym 45, 6348). -/
def v1_317 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_317_pair : verseCount .Greek v1_317 = 45 ∧ verseTotal .Greek v1_317 = 6348 := ⟨rfl, rfl⟩

/-- John 17:17 (Pym 46, 3745). -/
def v1_318 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Iota, .Alpha, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v1_318_pair : verseCount .Greek v1_318 = 46 ∧ verseTotal .Greek v1_318 = 3745 := ⟨rfl, rfl⟩

/-- John 17:18 (Pym 61, 6909). -/
def v1_319 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu]
  ]
theorem v1_319_pair : verseCount .Greek v1_319 = 61 ∧ verseTotal .Greek v1_319 = 6909 := ⟨rfl, rfl⟩

/-- John 17:19 (Pym 62, 7112). -/
def v1_320 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Gamma, .Iota, .Alpha, .Zeta, .Omega],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha]
  ]
theorem v1_320_pair : verseCount .Greek v1_320 = 62 ∧ verseTotal .Greek v1_320 = 7112 := ⟨rfl, rfl⟩

/-- John 17:20 (Pym 71, 11756). -/
def v1_321 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Omega],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v1_321_pair : verseCount .Greek v1_321 = 71 ∧ verseTotal .Greek v1_321 = 11756 := ⟨rfl, rfl⟩

/-- John 17:21 (Pym 97, 10954). -/
def v1_322 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Eta],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_322_pair : verseCount .Greek v1_322 = 97 ∧ verseTotal .Greek v1_322 = 10954 := ⟨rfl, rfl⟩

/-- John 17:22 (Pym 57, 6918). -/
def v1_323 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu]
  ]
theorem v1_323_pair : verseCount .Greek v1_323 = 57 ∧ verseTotal .Greek v1_323 = 6918 := ⟨rfl, rfl⟩

/-- John 17:23 (Pym 114, 12839). -/
def v1_324 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Eta],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Omega, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v1_324_pair : verseCount .Greek v1_324 = 114 ∧ verseTotal .Greek v1_324 = 12839 := ⟨rfl, rfl⟩

/-- John 17:24 (Pym 122, 13073). -/
def v1_325 : VerseOf .Greek := [
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Theta, .Epsilon, .Lambda, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Iota, .Nu, .Alpha],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .Nu],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Mu, .Eta, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .SigmaFinal],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_325_pair : verseCount .Greek v1_325 = 122 ∧ verseTotal .Greek v1_325 = 13073 := ⟨rfl, rfl⟩

/-- John 17:25 (Pym 74, 8567). -/
def v1_326 : VerseOf .Greek := [
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Nu, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Sigma, .Epsilon],
    [.Epsilon, .Gamma, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon],
    [.Mu, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal]
  ]
theorem v1_326_pair : verseCount .Greek v1_326 = 74 ∧ verseTotal .Greek v1_326 = 8567 := ⟨rfl, rfl⟩

/-- John 17:26 (Pym 79, 9116). -/
def v1_327 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Nu, .Omega, .Rho, .Iota, .Sigma, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Alpha, .Gamma, .Alpha, .Pi, .Eta],
    [.Eta, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta],
    [.Kappa, .Alpha, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v1_327_pair : verseCount .Greek v1_327 = 79 ∧ verseTotal .Greek v1_327 = 9116 := ⟨rfl, rfl⟩

/-- John 18:1 (Pym 115, 14383). -/
def v1_328 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Chi, .Epsilon, .Iota, .Mu, .Alpha, .Rho, .Rho, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Delta, .Rho, .Omega, .Nu],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Kappa, .Eta, .Pi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_328_pair : verseCount .Greek v1_328 = 115 ∧ verseTotal .Greek v1_328 = 14383 := ⟨rfl, rfl⟩

/-- John 18:2 (Pym 86, 10402). -/
def v1_329 : VerseOf .Greek := [
    [.Eta, .Delta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Eta, .Chi, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_329_pair : verseCount .Greek v1_329 = 86 ∧ verseTotal .Greek v1_329 = 10402 := ⟨rfl, rfl⟩

/-- John 18:3 (Pym 106, 14717). -/
def v1_330 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Chi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Phi, .Alpha, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Mu, .Pi, .Alpha, .Delta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Pi, .Lambda, .Omega, .Nu]
  ]
theorem v1_330_pair : verseCount .Greek v1_330 = 106 ∧ verseTotal .Greek v1_330 = 14717 := ⟨rfl, rfl⟩

/-- John 18:4 (Pym 68, 7165). -/
def v1_331 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Alpha],
    [.Epsilon, .Rho, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Alpha],
    [.Epsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon]
  ]
theorem v1_331_pair : verseCount .Greek v1_331 = 68 ∧ verseTotal .Greek v1_331 = 7165 := ⟨rfl, rfl⟩

/-- John 18:5 (Pym 94, 11079). -/
def v1_332 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v1_332_pair : verseCount .Greek v1_332 = 94 ∧ verseTotal .Greek v1_332 = 11079 := ⟨rfl, rfl⟩

/-- John 18:6 (Pym 54, 6472). -/
def v1_333 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Alpha, .Pi, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Omicron, .Pi, .Iota, .Sigma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Sigma, .Alpha, .Nu],
    [.Chi, .Alpha, .Mu, .Alpha, .Iota]
  ]
theorem v1_333_pair : verseCount .Greek v1_333 = 54 ∧ verseTotal .Greek v1_333 = 6472 := ⟨rfl, rfl⟩

/-- John 18:7 (Pym 62, 7096). -/
def v1_334 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Nu]
  ]
theorem v1_334_pair : verseCount .Greek v1_334 = 62 ∧ verseTotal .Greek v1_334 = 7096 := ⟨rfl, rfl⟩

/-- John 18:8 (Pym 67, 7409). -/
def v1_335 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Epsilon],
    [.Zeta, .Eta, .Tau, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Phi, .Epsilon, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu]
  ]
theorem v1_335_pair : verseCount .Greek v1_335 = 67 ∧ verseTotal .Greek v1_335 = 7409 := ⟨rfl, rfl⟩

/-- John 18:9 (Pym 62, 7766). -/
def v1_336 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Pi, .Omega, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha]
  ]
theorem v1_336_pair : verseCount .Greek v1_336 = 62 ∧ verseTotal .Greek v1_336 = 7766 := ⟨rfl, rfl⟩

/-- John 18:10 (Pym 125, 18175). -/
def v1_337 : VerseOf .Greek := [
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .Lambda, .Kappa, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Iota, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Omicron, .Psi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Omega, .Tau, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega],
    [.Mu, .Alpha, .Lambda, .Chi, .Omicron, .SigmaFinal]
  ]
theorem v1_337_pair : verseCount .Greek v1_337 = 125 ∧ verseTotal .Greek v1_337 = 18175 := ⟨rfl, rfl⟩

/-- John 18:11 (Pym 86, 10754). -/
def v1_338 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Beta, .Alpha, .Lambda, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Mu, .Alpha, .Chi, .Alpha, .Iota, .Rho, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Eta, .Kappa, .Eta, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Tau, .Eta, .Rho],
    [.Omicron, .Upsilon],
    [.Mu, .Eta],
    [.Pi, .Iota, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v1_338_pair : verseCount .Greek v1_338 = 86 ∧ verseTotal .Greek v1_338 = 10754 := ⟨rfl, rfl⟩

/-- John 18:12 (Pym 79, 9242). -/
def v1_339 : VerseOf .Greek := [
    [.Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_339_pair : verseCount .Greek v1_339 = 79 ∧ verseTotal .Greek v1_339 = 9242 := ⟨rfl, rfl⟩

/-- John 18:13 (Pym 77, 8467). -/
def v1_340 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Nu, .Alpha, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Nu, .Theta, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha],
    [.Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Nu, .Iota, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon]
  ]
theorem v1_340_pair : verseCount .Greek v1_340 = 77 ∧ verseTotal .Greek v1_340 = 8467 := ⟨rfl, rfl⟩

/-- John 18:14 (Pym 79, 9161). -/
def v1_341 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Sigma, .Upsilon, .Mu, .Phi, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Epsilon, .Nu, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon]
  ]
theorem v1_341_pair : verseCount .Greek v1_341 = 79 ∧ verseTotal .Greek v1_341 = 9161 := ⟨rfl, rfl⟩

/-- John 18:15 (Pym 124, 16258). -/
def v1_342 : VerseOf .Greek := [
    [.Eta, .Kappa, .Omicron, .Lambda, .Omicron, .Upsilon, .Theta, .Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Upsilon, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v1_342_pair : verseCount .Greek v1_342 = 124 ∧ verseTotal .Greek v1_342 = 16258 := ⟨rfl, rfl⟩

/-- John 18:16 (Pym 111, 13572). -/
def v1_343 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Rho, .Alpha],
    [.Epsilon, .Xi, .Omega],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Omicron],
    [.Alpha, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Eta],
    [.Theta, .Upsilon, .Rho, .Omega, .Rho, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .Nu]
  ]
theorem v1_343_pair : verseCount .Greek v1_343 = 111 ∧ verseTotal .Greek v1_343 = 13572 := ⟨rfl, rfl⟩

/-- John 18:17 (Pym 89, 12851). -/
def v1_344 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Epsilon, .Tau, .Rho, .Omega],
    [.Eta],
    [.Pi, .Alpha, .Iota, .Delta, .Iota, .Sigma, .Kappa, .Eta],
    [.Eta],
    [.Theta, .Upsilon, .Rho, .Omega, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_344_pair : verseCount .Greek v1_344 = 89 ∧ verseTotal .Greek v1_344 = 12851 := ⟨rfl, rfl⟩

/-- John 18:18 (Pym 122, 11741). -/
def v1_345 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Iota],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Alpha, .Kappa, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Pi, .Omicron, .Iota, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Psi, .Upsilon, .Chi, .Omicron, .SigmaFinal],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omicron],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v1_345_pair : verseCount .Greek v1_345 = 122 ∧ verseTotal .Greek v1_345 = 11741 := ⟨rfl, rfl⟩

/-- John 18:19 (Pym 71, 11096). -/
def v1_346 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Delta, .Iota, .Delta, .Alpha, .Chi, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_346_pair : verseCount .Greek v1_346 = 71 ∧ verseTotal .Greek v1_346 = 11096 := ⟨rfl, rfl⟩

/-- John 18:20 (Pym 136, 17892). -/
def v1_347 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Kappa, .Alpha],
    [.Tau, .Omega],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omega],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Delta, .Iota, .Delta, .Alpha, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Kappa, .Rho, .Upsilon, .Pi, .Tau, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
  ]
theorem v1_347_pair : verseCount .Greek v1_347 = 136 ∧ verseTotal .Greek v1_347 = 17892 := ⟨rfl, rfl⟩

/-- John 18:21 (Pym 70, 8758). -/
def v1_348 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Eta, .Kappa, .Omicron, .Omicron, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Iota, .Delta, .Alpha, .Sigma, .Iota, .Nu],
    [.Alpha],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Omega]
  ]
theorem v1_348_pair : verseCount .Greek v1_348 = 70 ∧ verseTotal .Greek v1_348 = 8758 := ⟨rfl, rfl⟩

/-- John 18:22 (Pym 92, 15878). -/
def v1_349 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Omega, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Rho, .Alpha, .Pi, .Iota, .Sigma, .Mu, .Alpha],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Nu, .Eta],
    [.Tau, .Omega],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota]
  ]
theorem v1_349_pair : verseCount .Greek v1_349 = 92 ∧ verseTotal .Greek v1_349 = 15878 := ⟨rfl, rfl⟩

/-- John 18:23 (Pym 73, 8452). -/
def v1_350 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v1_350_pair : verseCount .Greek v1_350 = 73 ∧ verseTotal .Greek v1_350 = 8452 := ⟨rfl, rfl⟩

/-- John 18:24 (Pym 55, 4907). -/
def v1_351 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Nu, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha]
  ]
theorem v1_351_pair : verseCount .Greek v1_351 = 55 ∧ verseTotal .Greek v1_351 = 4907 := ⟨rfl, rfl⟩

/-- John 18:25 (Pym 104, 12425). -/
def v1_352 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Iota, .Mu, .Omega, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Rho, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_352_pair : verseCount .Greek v1_352 = 104 ∧ verseTotal .Greek v1_352 = 12425 := ⟨rfl, rfl⟩

/-- John 18:26 (Pym 93, 16084). -/
def v1_353 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Delta, .Omicron, .Upsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Sigma, .Upsilon, .Gamma, .Gamma, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Omicron, .Psi, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omega, .Tau, .Iota, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Omega],
    [.Sigma, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Kappa, .Eta, .Pi, .Omega],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_353_pair : verseCount .Greek v1_353 = 93 ∧ verseTotal .Greek v1_353 = 16084 := ⟨rfl, rfl⟩

/-- John 18:27 (Pym 46, 6507). -/
def v1_354 : VerseOf .Greek := [
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Rho, .Nu, .Eta, .Sigma, .Alpha, .Tau, .Omicron],
    [.Pi, .Epsilon, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega, .Rho],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_354_pair : verseCount .Greek v1_354 = 46 ∧ verseTotal .Greek v1_354 = 6507 := ⟨rfl, rfl⟩

/-- John 18:28 (Pym 120, 14976). -/
def v1_355 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Alpha, .Phi, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omega, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Mu, .Iota, .Alpha, .Nu, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Phi, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha]
  ]
theorem v1_355_pair : verseCount .Greek v1_355 = 120 ∧ verseTotal .Greek v1_355 = 14976 := ⟨rfl, rfl⟩

/-- John 18:29 (Pym 80, 10914). -/
def v1_356 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Iota, .Alpha, .Nu],
    [.Phi, .Epsilon, .Rho, .Epsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v1_356_pair : verseCount .Greek v1_356 = 80 ∧ verseTotal .Greek v1_356 = 10914 := ⟨rfl, rfl⟩

/-- John 18:30 (Pym 68, 7242). -/
def v1_357 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Eta, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Alpha, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_357_pair : verseCount .Greek v1_357 = 68 ∧ verseTotal .Greek v1_357 = 7242 := ⟨rfl, rfl⟩

/-- John 18:31 (Pym 118, 12557). -/
def v1_358 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Alpha, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Eta, .Mu, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Alpha]
  ]
theorem v1_358_pair : verseCount .Greek v1_358 = 118 ∧ verseTotal .Greek v1_358 = 12557 := ⟨rfl, rfl⟩

/-- John 18:32 (Pym 67, 7218). -/
def v1_359 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Omicron],
    [.Lambda, .Omicron, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Sigma, .Eta, .Mu, .Alpha, .Iota, .Nu, .Omega, .Nu],
    [.Pi, .Omicron, .Iota, .Omega],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Theta, .Nu, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Nu]
  ]
theorem v1_359_pair : verseCount .Greek v1_359 = 67 ∧ verseTotal .Greek v1_359 = 7218 := ⟨rfl, rfl⟩

/-- John 18:33 (Pym 95, 12392). -/
def v1_360 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Phi, .Omega, .Nu, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Sigma, .Upsilon],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_360_pair : verseCount .Greek v1_360 = 95 ∧ verseTotal .Greek v1_360 = 12392 := ⟨rfl, rfl⟩

/-- John 18:34 (Pym 59, 5995). -/
def v1_361 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Eta],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v1_361_pair : verseCount .Greek v1_361 = 59 ∧ verseTotal .Greek v1_361 = 5995 := ⟨rfl, rfl⟩

/-- John 18:35 (Pym 86, 7801). -/
def v1_362 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Alpha, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal]
  ]
theorem v1_362_pair : verseCount .Greek v1_362 = 86 ∧ verseTotal .Greek v1_362 = 7801 := ⟨rfl, rfl⟩

/-- John 18:36 (Pym 174, 17028). -/
def v1_363 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Eta, .Gamma, .Omega, .Nu, .Iota, .Zeta, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Theta, .Omega],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Nu, .Upsilon, .Nu],
    [.Delta, .Epsilon],
    [.Eta],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha],
    [.Eta],
    [.Epsilon, .Mu, .Eta],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu]
  ]
theorem v1_363_pair : verseCount .Greek v1_363 = 174 ∧ verseTotal .Greek v1_363 = 17028 := ⟨rfl, rfl⟩

/-- John 18:37 (Pym 184, 21496). -/
def v1_364 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa, .Omicron, .Upsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Kappa, .Omicron, .Sigma, .Mu, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Omega],
    [.Tau, .Eta],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Omega, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal]
  ]
theorem v1_364_pair : verseCount .Greek v1_364 = 184 ∧ verseTotal .Greek v1_364 = 21496 := ⟨rfl, rfl⟩

/-- John 18:38 (Pym 117, 14209). -/
def v1_365 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omega, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v1_365_pair : verseCount .Greek v1_365 = 117 ∧ verseTotal .Greek v1_365 = 14209 := ⟨rfl, rfl⟩

/-- John 18:39 (Pym 88, 12478). -/
def v1_366 : VerseOf .Greek := [
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Upsilon, .Nu, .Eta, .Theta, .Epsilon, .Iota, .Alpha],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Sigma, .Theta, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_366_pair : verseCount .Greek v1_366 = 88 ∧ verseTotal .Greek v1_366 = 12478 := ⟨rfl, rfl⟩

/-- John 18:40 (Pym 68, 5206). -/
def v1_367 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Rho, .Alpha, .Beta, .Beta, .Alpha, .SigmaFinal],
    [.Lambda, .Eta, .Sigma, .Tau, .Eta, .SigmaFinal]
  ]
theorem v1_367_pair : verseCount .Greek v1_367 = 68 ∧ verseTotal .Greek v1_367 = 5206 := ⟨rfl, rfl⟩

/-- John 19:1 (Pym 44, 4852). -/
def v1_368 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Sigma, .Tau, .Iota, .Gamma, .Omega, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_368_pair : verseCount .Greek v1_368 = 44 ∧ verseTotal .Greek v1_368 = 4852 := ⟨rfl, rfl⟩

/-- John 19:2 (Pym 96, 10713). -/
def v1_369 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Pi, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Omega, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Eta, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Eta],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v1_369_pair : verseCount .Greek v1_369 = 96 ∧ verseTotal .Greek v1_369 = 10713 := ⟨rfl, rfl⟩

/-- John 19:3 (Pym 77, 9432). -/
def v1_370 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Delta, .Iota, .Delta, .Omicron, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Rho, .Alpha, .Pi, .Iota, .Sigma, .Mu, .Alpha, .Tau, .Alpha]
  ]
theorem v1_370_pair : verseCount .Greek v1_370 = 77 ∧ verseTotal .Greek v1_370 = 9432 := ⟨rfl, rfl⟩

/-- John 19:4 (Pym 96, 11711). -/
def v1_371 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Alpha, .Gamma, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Iota, .Nu, .Alpha],
    [.Gamma, .Nu, .Omega, .Tau, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_371_pair : verseCount .Greek v1_371 = 96 ∧ verseTotal .Greek v1_371 = 11711 := ⟨rfl, rfl⟩

/-- John 19:5 (Pym 93, 11468). -/
def v1_372 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Phi, .Omicron, .Rho, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Kappa, .Alpha, .Nu, .Theta, .Iota, .Nu, .Omicron, .Nu],
    [.Sigma, .Tau, .Epsilon, .Phi, .Alpha, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Omicron, .Rho, .Phi, .Upsilon, .Rho, .Omicron, .Upsilon, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal]
  ]
theorem v1_372_pair : verseCount .Greek v1_372 = 93 ∧ verseTotal .Greek v1_372 = 11468 := ⟨rfl, rfl⟩

/-- John 19:6 (Pym 152, 21064). -/
def v1_373 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Upsilon, .Chi],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omega],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu]
  ]
theorem v1_373_pair : verseCount .Greek v1_373 = 152 ∧ verseTotal .Greek v1_373 = 21064 := ⟨rfl, rfl⟩

/-- John 19:7 (Pym 97, 8560). -/
def v1_374 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Omicron, .Phi, .Epsilon, .Iota, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Upsilon, .Iota, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Epsilon, .Nu]
  ]
theorem v1_374_pair : verseCount .Greek v1_374 = 97 ∧ verseTotal .Greek v1_374 = 8560 := ⟨rfl, rfl⟩

/-- John 19:8 (Pym 48, 5065). -/
def v1_375 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta]
  ]
theorem v1_375_pair : verseCount .Greek v1_375 = 48 ∧ verseTotal .Greek v1_375 = 5065 := ⟨rfl, rfl⟩

/-- John 19:9 (Pym 86, 9709). -/
def v1_376 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Sigma, .Upsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_376_pair : verseCount .Greek v1_376 = 86 ∧ verseTotal .Greek v1_376 = 9709 := ⟨rfl, rfl⟩

/-- John 19:10 (Pym 89, 12508). -/
def v1_377 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Iota, .Delta, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v1_377_pair : verseCount .Greek v1_377 = 89 ∧ verseTotal .Greek v1_377 = 12508 := ⟨rfl, rfl⟩

/-- John 19:11 (Pym 114, 11470). -/
def v1_378 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Chi, .Epsilon, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Delta, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Sigma, .Omicron, .Iota],
    [.Mu, .Epsilon, .Iota, .Zeta, .Omicron, .Nu, .Alpha],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota]
  ]
theorem v1_378_pair : verseCount .Greek v1_378 = 114 ∧ verseTotal .Greek v1_378 = 11470 := ⟨rfl, rfl⟩

/-- John 19:12 (Pym 143, 15596). -/
def v1_379 : VerseOf .Greek := [
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Tau, .Epsilon, .Iota],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota],
    [.Phi, .Iota, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Omega, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota]
  ]
theorem v1_379_pair : verseCount .Greek v1_379 = 143 ∧ verseTotal .Greek v1_379 = 15596 := ⟨rfl, rfl⟩

/-- John 19:13 (Pym 116, 13039). -/
def v1_380 : VerseOf .Greek := [
    [.Omicron],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Lambda, .Omicron, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Epsilon, .Xi, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Alpha, .Theta, .Iota, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Lambda, .Iota, .Theta, .Omicron, .Sigma, .Tau, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Delta, .Epsilon],
    [.Gamma, .Alpha, .Beta, .Beta, .Alpha, .Theta, .Alpha]
  ]
theorem v1_380_pair : verseCount .Greek v1_380 = 116 ∧ verseTotal .Greek v1_380 = 13039 := ⟨rfl, rfl⟩

/-- John 19:14 (Pym 69, 8492). -/
def v1_381 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Sigma, .Chi, .Alpha],
    [.Omega, .Rho, .Alpha],
    [.Eta, .Nu],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v1_381_pair : verseCount .Greek v1_381 = 69 ∧ verseTotal .Greek v1_381 = 8492 := ⟨rfl, rfl⟩

/-- John 19:15 (Pym 132, 14910). -/
def v1_382 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Sigma, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Iota],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Alpha, .Rho, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Omega],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Alpha],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha]
  ]
theorem v1_382_pair : verseCount .Greek v1_382 = 132 ∧ verseTotal .Greek v1_382 = 14910 := ⟨rfl, rfl⟩

/-- John 19:16 (Pym 59, 7958). -/
def v1_383 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Nu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_383_pair : verseCount .Greek v1_383 = 59 ∧ verseTotal .Greek v1_383 = 7958 := ⟨rfl, rfl⟩

/-- John 19:17 (Pym 82, 8018). -/
def v1_384 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Sigma, .Tau, .Alpha, .Zeta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Xi, .Eta, .Lambda, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Rho, .Alpha, .Nu, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Omicron],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Gamma, .Omicron, .Lambda, .Gamma, .Omicron, .Theta, .Alpha]
  ]
theorem v1_384_pair : verseCount .Greek v1_384 = 82 ∧ verseTotal .Greek v1_384 = 8018 := ⟨rfl, rfl⟩

/-- John 19:18 (Pym 74, 9461). -/
def v1_385 : VerseOf .Greek := [
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Tau, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu]
  ]
theorem v1_385_pair : verseCount .Greek v1_385 = 74 ∧ verseTotal .Greek v1_385 = 9461 := ⟨rfl, rfl⟩

/-- John 19:19 (Pym 99, 10933). -/
def v1_386 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Rho, .Alpha, .Psi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Tau, .Lambda, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Eta, .Kappa, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
  ]
theorem v1_386_pair : verseCount .Greek v1_386 = 99 ∧ verseTotal .Greek v1_386 = 10933 := ⟨rfl, rfl⟩

/-- John 19:20 (Pym 130, 16956). -/
def v1_387 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Iota, .Tau, .Lambda, .Omicron, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Gamma, .Nu, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Omicron],
    [.Tau, .Omicron, .Pi, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Eta],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Nu],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Sigma, .Tau, .Iota],
    [.Epsilon, .Lambda, .Lambda, .Eta, .Nu, .Iota, .Sigma, .Tau, .Iota]
  ]
theorem v1_387_pair : verseCount .Greek v1_387 = 130 ∧ verseTotal .Greek v1_387 = 16956 := ⟨rfl, rfl⟩

/-- John 19:21 (Pym 107, 15039). -/
def v1_388 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Mu, .Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Lambda, .Lambda],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .Mu, .Iota]
  ]
theorem v1_388_pair : verseCount .Greek v1_388 = 107 ∧ verseTotal .Greek v1_388 = 15039 := ⟨rfl, rfl⟩

/-- John 19:22 (Pym 31, 2290). -/
def v1_389 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Alpha],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Phi, .Alpha]
  ]
theorem v1_389_pair : verseCount .Greek v1_389 = 31 ∧ verseTotal .Greek v1_389 = 2290 := ⟨rfl, rfl⟩

/-- John 19:23 (Pym 150, 22555). -/
def v1_390 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Omicron, .Tau, .Epsilon],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha],
    [.Mu, .Epsilon, .Rho, .Eta],
    [.Epsilon, .Kappa, .Alpha, .Sigma, .Tau, .Omega],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Tau, .Omega, .Nu, .Alpha],
    [.Eta, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Chi, .Iota, .Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Alpha, .Phi, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Phi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Iota],
    [.Omicron, .Lambda, .Omicron, .Upsilon]
  ]
theorem v1_390_pair : verseCount .Greek v1_390 = 150 ∧ verseTotal .Greek v1_390 = 22555 := ⟨rfl, rfl⟩

/-- John 19:24 (Pym 183, 20502). -/
def v1_391 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Sigma, .Chi, .Iota, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Lambda, .Alpha, .Chi, .Omega, .Mu, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Eta],
    [.Eta],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Delta, .Iota, .Epsilon, .Mu, .Epsilon, .Rho, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Mu, .Omicron, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Omicron, .Nu],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu]
  ]
theorem v1_391_pair : verseCount .Greek v1_391 = 183 ∧ verseTotal .Greek v1_391 = 20502 := ⟨rfl, rfl⟩

/-- John 19:25 (Pym 100, 12175). -/
def v1_392 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Sigma, .Tau, .Eta, .Kappa, .Epsilon, .Iota, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Lambda, .Omega, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Iota, .Alpha],
    [.Eta],
    [.Mu, .Alpha, .Gamma, .Delta, .Alpha, .Lambda, .Eta, .Nu, .Eta]
  ]
theorem v1_392_pair : verseCount .Greek v1_392 = 100 ∧ verseTotal .Greek v1_392 = 12175 := ⟨rfl, rfl⟩

/-- John 19:26 (Pym 79, 8673). -/
def v1_393 : VerseOf .Greek := [
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Delta, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Pi, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Mu, .Eta, .Tau, .Rho, .Iota],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota],
    [.Iota, .Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v1_393_pair : verseCount .Greek v1_393 = 79 ∧ verseTotal .Greek v1_393 = 8673 := ⟨rfl, rfl⟩

/-- John 19:27 (Pym 76, 7036). -/
def v1_394 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Tau, .Alpha],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Tau, .Omega],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta],
    [.Iota, .Delta, .Epsilon],
    [.Eta],
    [.Mu, .Eta, .Tau, .Eta, .Rho],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Omicron],
    [.Mu, .Alpha, .Theta, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha],
    [.Iota, .Delta, .Iota, .Alpha]
  ]
theorem v1_394_pair : verseCount .Greek v1_394 = 76 ∧ verseTotal .Greek v1_394 = 7036 := ⟨rfl, rfl⟩

/-- John 19:28 (Pym 68, 8866). -/
def v1_395 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Eta, .Delta, .Eta],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Omega, .Theta, .Eta],
    [.Eta],
    [.Gamma, .Rho, .Alpha, .Phi, .Eta],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota],
    [.Delta, .Iota, .Psi, .Omega]
  ]
theorem v1_395_pair : verseCount .Greek v1_395 = 68 ∧ verseTotal .Greek v1_395 = 8866 := ⟨rfl, rfl⟩

/-- John 19:29 (Pym 88, 13024). -/
def v1_396 : VerseOf .Greek := [
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Tau, .Omicron],
    [.Omicron, .Xi, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Sigma, .Pi, .Omicron, .Gamma, .Gamma, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Omicron, .Xi, .Omicron, .Upsilon, .SigmaFinal],
    [.Upsilon, .Sigma, .Sigma, .Omega, .Pi, .Omega],
    [.Pi, .Epsilon, .Rho, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha, .Tau, .Iota]
  ]
theorem v1_396_pair : verseCount .Greek v1_396 = 88 ∧ verseTotal .Greek v1_396 = 13024 := ⟨rfl, rfl⟩

/-- John 19:30 (Pym 76, 7347). -/
def v1_397 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Omicron, .Xi, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Epsilon, .Tau, .Epsilon, .Lambda, .Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omega, .Kappa, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha]
  ]
theorem v1_397_pair : verseCount .Greek v1_397 = 76 ∧ verseTotal .Greek v1_397 = 7347 := ⟨rfl, rfl⟩

/-- John 19:31 (Pym 158, 18722). -/
def v1_398 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Kappa, .Epsilon, .Upsilon, .Eta],
    [.Eta, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Mu, .Eta],
    [.Mu, .Epsilon, .Iota, .Nu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omicron, .Upsilon],
    [.Tau, .Alpha],
    [.Sigma, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omega],
    [.Eta, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Eta],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Beta, .Beta, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Iota, .Lambda, .Alpha, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Alpha, .Gamma, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Rho, .Theta, .Omega, .Sigma, .Iota, .Nu]
  ]
theorem v1_398_pair : verseCount .Greek v1_398 = 158 ∧ verseTotal .Greek v1_398 = 18722 := ⟨rfl, rfl⟩

/-- John 19:32 (Pym 82, 13075). -/
def v1_399 : VerseOf .Greek := [
    [.Eta, .Lambda, .Theta, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Alpha, .Xi, .Alpha, .Nu],
    [.Tau, .Alpha],
    [.Sigma, .Kappa, .Epsilon, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Alpha, .Upsilon, .Rho, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v1_399_pair : verseCount .Greek v1_399 = 82 ∧ verseTotal .Greek v1_399 = 13075 := ⟨rfl, rfl⟩
