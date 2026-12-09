/-!
# The Tapestry — NT 05-Ac, part 3 of 3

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


/-- Acts 22:23 (Pym 71, 9358). -/
def v2_0 : VerseOf .Greek := [
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Alpha, .Zeta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Iota, .Pi, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Iota, .Mu, .Alpha, .Tau, .Iota, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Omicron, .Nu, .Iota, .Omicron, .Rho, .Tau, .Omicron, .Nu],
    [.Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Epsilon, .Rho, .Alpha]
  ]
theorem v2_0_pair : verseCount .Greek v2_0 = 71 ∧ verseTotal .Greek v2_0 = 9358 := ⟨rfl, rfl⟩

/-- Acts 22:24 (Pym 116, 13696). -/
def v2_1 : VerseOf .Greek := [
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Xi, .Iota, .Nu],
    [.Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Phi, .Omega, .Nu, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_1_pair : verseCount .Greek v2_1 = 116 ∧ verseTotal .Greek v2_1 = 13696 := ⟨rfl, rfl⟩

/-- Acts 22:25 (Pym 117, 13339). -/
def v2_2 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Epsilon, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Mu, .Alpha, .Sigma, .Iota, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Rho, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi, .Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Mu, .Alpha, .Sigma, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v2_2_pair : verseCount .Greek v2_2 = 117 ∧ verseTotal .Greek v2_2 = 13339 := ⟨rfl, rfl⟩

/-- Acts 22:26 (Pym 100, 13469). -/
def v2_3 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Tau, .Omega],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omega],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_3_pair : verseCount .Greek v2_3 = 100 ∧ verseTotal .Greek v2_3 = 13469 := ⟨rfl, rfl⟩

/-- Acts 22:27 (Pym 57, 7347). -/
def v2_4 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Lambda, .Epsilon, .Gamma, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Sigma, .Upsilon],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Eta],
    [.Nu, .Alpha, .Iota]
  ]
theorem v2_4_pair : verseCount .Greek v2_4 = 57 ∧ verseTotal .Greek v2_4 = 7347 := ⟨rfl, rfl⟩

/-- Acts 22:28 (Pym 95, 9459). -/
def v2_5 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Eta, .Nu],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Phi, .Eta],
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Gamma, .Epsilon, .Gamma, .Epsilon, .Nu, .Nu, .Eta, .Mu, .Alpha, .Iota]
  ]
theorem v2_5_pair : verseCount .Greek v2_5 = 95 ∧ verseTotal .Greek v2_5 = 9459 := ⟨rfl, rfl⟩

/-- Acts 22:29 (Pym 115, 13741). -/
def v2_6 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Epsilon, .Tau, .Alpha, .Zeta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Phi, .Omicron, .Beta, .Eta, .Theta, .Eta],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v2_6_pair : verseCount .Greek v2_6 = 115 ∧ verseTotal .Greek v2_6 = 13741 := ⟨rfl, rfl⟩

/-- Acts 22:30 (Pym 166, 19802). -/
def v2_7 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .Gamma, .Omega, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_7_pair : verseCount .Greek v2_7 = 166 ∧ verseTotal .Greek v2_7 = 19802 := ⟨rfl, rfl⟩

/-- Acts 23:1 (Pym 103, 13164). -/
def v2_8 : VerseOf .Greek := [
    [.Alpha, .Tau, .Epsilon, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Pi, .Alpha, .Sigma, .Eta],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Epsilon, .Iota],
    [.Alpha, .Gamma, .Alpha, .Theta, .Eta],
    [.Pi, .Epsilon, .Pi, .Omicron, .Lambda, .Iota, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v2_8_pair : verseCount .Greek v2_8 = 103 ∧ verseTotal .Greek v2_8 = 13164 := ⟨rfl, rfl⟩

/-- Acts 23:2 (Pym 64, 9443). -/
def v2_9 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Xi, .Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Upsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Omicron, .Mu, .Alpha]
  ]
theorem v2_9_pair : verseCount .Greek v2_9 = 64 ∧ verseTotal .Greek v2_9 = 9443 := ⟨rfl, rfl⟩

/-- Acts 23:3 (Pym 121, 12046). -/
def v2_10 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Tau, .Upsilon, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Sigma, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .Chi, .Epsilon],
    [.Kappa, .Epsilon, .Kappa, .Omicron, .Nu, .Iota, .Alpha, .Mu, .Epsilon, .Nu, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Theta, .Eta],
    [.Kappa, .Rho, .Iota, .Nu, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Nu, .Omicron, .Mu, .Omega, .Nu],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Tau, .Upsilon, .Pi, .Tau, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_10_pair : verseCount .Greek v2_10 = 121 ∧ verseTotal .Greek v2_10 = 12046 := ⟨rfl, rfl⟩

/-- Acts 23:4 (Pym 46, 5221). -/
def v2_11 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Iota, .Delta, .Omicron, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_11_pair : verseCount .Greek v2_11 = 46 ∧ verseTotal .Greek v2_11 = 5221 := ⟨rfl, rfl⟩

/-- Acts 23:5 (Pym 89, 11123). -/
def v2_12 : VerseOf .Greek := [
    [.Epsilon, .Phi, .Eta],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Kappa],
    [.Eta, .Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Pi, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Kappa, .Omega, .SigmaFinal]
  ]
theorem v2_12_pair : verseCount .Greek v2_12 = 89 ∧ verseTotal .Greek v2_12 = 11123 := ⟨rfl, rfl⟩

/-- Acts 23:6 (Pym 163, 20235). -/
def v2_13 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Zeta, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v2_13_pair : verseCount .Greek v2_13 = 163 ∧ verseTotal .Greek v2_13 = 20235 := ⟨rfl, rfl⟩

/-- Acts 23:7 (Pym 78, 11063). -/
def v2_14 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Sigma, .Tau, .Alpha, .Sigma, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Sigma, .Chi, .Iota, .Sigma, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal]
  ]
theorem v2_14_pair : verseCount .Greek v2_14 = 78 ∧ verseTotal .Greek v2_14 = 11063 := ⟨rfl, rfl⟩

/-- Acts 23:8 (Pym 94, 7380). -/
def v2_15 : VerseOf .Greek := [
    [.Sigma, .Alpha, .Delta, .Delta, .Omicron, .Upsilon, .Kappa, .Alpha, .Iota, .Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha],
    [.Alpha, .Mu, .Phi, .Omicron, .Tau, .Epsilon, .Rho, .Alpha]
  ]
theorem v2_15_pair : verseCount .Greek v2_15 = 94 ∧ verseTotal .Greek v2_15 = 7380 := ⟨rfl, rfl⟩

/-- Acts 23:9 (Pym 157, 20685). -/
def v2_16 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Rho, .Alpha, .Upsilon, .Gamma, .Eta],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Epsilon, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omega, .Nu],
    [.Delta, .Iota, .Epsilon, .Mu, .Alpha, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Iota, .Sigma, .Kappa, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_16_pair : verseCount .Greek v2_16 = 157 ∧ verseTotal .Greek v2_16 = 20685 := ⟨rfl, rfl⟩

/-- Acts 23:10 (Pym 141, 16157). -/
def v2_17 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Phi, .Omicron, .Beta, .Eta, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Iota, .Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Nu],
    [.Alpha, .Rho, .Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v2_17_pair : verseCount .Greek v2_17 = 141 ∧ verseTotal .Greek v2_17 = 16157 := ⟨rfl, rfl⟩

/-- Acts 23:11 (Pym 113, 14664). -/
def v2_18 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Theta, .Alpha, .Rho, .Sigma, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Delta, .Iota, .Epsilon, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omega],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Omicron, .Upsilon, .Tau, .Omega],
    [.Sigma, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Eta, .Nu],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v2_18_pair : verseCount .Greek v2_18 = 113 ∧ verseTotal .Greek v2_18 = 14664 := ⟨rfl, rfl⟩

/-- Acts 23:12 (Pym 118, 12464). -/
def v2_19 : VerseOf .Greek := [
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Omicron, .Phi, .Eta, .Nu],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v2_19_pair : verseCount .Greek v2_19 = 118 ∧ verseTotal .Greek v2_19 = 12464 := ⟨rfl, rfl⟩

/-- Acts 23:13 (Pym 57, 6177). -/
def v2_20 : VerseOf .Greek := [
    [.Eta, .Sigma, .Alpha, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Nu, .Omega, .Mu, .Omicron, .Sigma, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v2_20_pair : verseCount .Greek v2_20 = 57 ∧ verseTotal .Greek v2_20 = 6177 := ⟨rfl, rfl⟩

/-- Acts 23:14 (Pym 130, 13727). -/
def v2_21 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Alpha, .Nu, .Alpha, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Upsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu]
  ]
theorem v2_21_pair : verseCount .Greek v2_21 = 130 ∧ verseTotal .Greek v2_21 = 13727 := ⟨rfl, rfl⟩

/-- Acts 23:15 (Pym 166, 22832). -/
def v2_22 : VerseOf .Greek := [
    [.Nu, .Upsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Tau, .Omega],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omega],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omega],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .Gamma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Gamma, .Iota, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Epsilon, .Sigma, .Mu, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_22_pair : verseCount .Greek v2_22 = 166 ∧ verseTotal .Greek v2_22 = 22832 := ⟨rfl, rfl⟩

/-- Acts 23:16 (Pym 97, 9841). -/
def v2_23 : VerseOf .Greek := [
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Upsilon, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Rho, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega]
  ]
theorem v2_23_pair : verseCount .Greek v2_23 = 97 ∧ verseTotal .Greek v2_23 = 9841 := ⟨rfl, rfl⟩

/-- Acts 23:17 (Pym 105, 12835). -/
def v2_24 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Alpha, .Pi, .Alpha, .Gamma, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_24_pair : verseCount .Greek v2_24 = 105 ∧ verseTotal .Greek v2_24 = 12835 := ⟨rfl, rfl⟩

/-- Acts 23:18 (Pym 137, 14150). -/
def v2_25 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Eta, .Rho, .Omega, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Alpha, .Gamma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Tau, .Iota],
    [.Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v2_25_pair : verseCount .Greek v2_25 = 137 ∧ verseTotal .Greek v2_25 = 14150 := ⟨rfl, rfl⟩

/-- Acts 23:19 (Pym 95, 10314). -/
def v2_26 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Iota, .Delta, .Iota, .Alpha, .Nu],
    [.Epsilon, .Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Epsilon, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v2_26_pair : verseCount .Greek v2_26 = 95 ∧ verseTotal .Greek v2_26 = 10314 := ⟨rfl, rfl⟩

/-- Acts 23:20 (Pym 126, 14104). -/
def v2_27 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Alpha, .Gamma, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Pi, .Upsilon, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_27_pair : verseCount .Greek v2_27 = 126 ∧ verseTotal .Greek v2_27 = 14104 := ⟨rfl, rfl⟩

/-- Acts 23:21 (Pym 185, 20455). -/
def v2_28 : VerseOf .Greek := [
    [.Sigma, .Upsilon],
    [.Omicron, .Upsilon, .Nu],
    [.Mu, .Eta],
    [.Pi, .Epsilon, .Iota, .Sigma, .Theta, .Eta, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Xi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Epsilon, .Rho, .Alpha, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Mu, .Alpha, .Tau, .Iota, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Phi, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Pi, .Iota, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Omega, .Sigma, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .Nu]
  ]
theorem v2_28_pair : verseCount .Greek v2_28 = 185 ∧ verseTotal .Greek v2_28 = 20455 := ⟨rfl, rfl⟩

/-- Acts 23:22 (Pym 86, 7663). -/
def v2_29 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Sigma, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Epsilon, .Alpha, .Nu, .Iota, .Sigma, .Kappa, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Iota],
    [.Epsilon, .Kappa, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v2_29_pair : verseCount .Greek v2_29 = 86 ∧ verseTotal .Greek v2_29 = 7663 := ⟨rfl, rfl⟩

/-- Acts 23:23 (Pym 169, 20863). -/
def v2_30 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Delta, .Upsilon, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Tau, .Omicron, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Tau, .Epsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Pi, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Epsilon, .Xi, .Iota, .Omicron, .Lambda, .Alpha, .Beta, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Rho, .Iota, .Tau, .Eta, .SigmaFinal],
    [.Omega, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_30_pair : verseCount .Greek v2_30 = 169 ∧ verseTotal .Greek v2_30 = 20863 := ⟨rfl, rfl⟩

/-- Acts 23:24 (Pym 71, 7411). -/
def v2_31 : VerseOf .Greek := [
    [.Kappa, .Tau, .Eta, .Nu, .Eta],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Iota, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Omega, .Sigma, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Phi, .Eta, .Lambda, .Iota, .Kappa, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Alpha]
  ]
theorem v2_31_pair : verseCount .Greek v2_31 = 71 ∧ verseTotal .Greek v2_31 = 7411 := ⟨rfl, rfl⟩

/-- Acts 23:25 (Pym 36, 5594). -/
def v2_32 : VerseOf .Greek := [
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Upsilon, .Pi, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_32_pair : verseCount .Greek v2_32 = 36 ∧ verseTotal .Greek v2_32 = 5594 := ⟨rfl, rfl⟩

/-- Acts 23:26 (Pym 44, 5947). -/
def v2_33 : VerseOf .Greek := [
    [.Kappa, .Lambda, .Alpha, .Upsilon, .Delta, .Iota, .Omicron, .SigmaFinal],
    [.Lambda, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Rho, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Omega],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Iota],
    [.Phi, .Eta, .Lambda, .Iota, .Kappa, .Iota],
    [.Chi, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v2_33_pair : verseCount .Greek v2_33 = 44 ∧ verseTotal .Greek v2_33 = 5947 := ⟨rfl, rfl⟩

/-- Acts 23:27 (Pym 121, 16847). -/
def v2_34 : VerseOf .Greek := [
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Eta, .Mu, .Phi, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Upsilon, .Pi],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Epsilon, .Upsilon, .Mu, .Alpha, .Tau, .Iota],
    [.Epsilon, .Xi, .Epsilon, .Iota, .Lambda, .Alpha, .Mu, .Eta, .Nu],
    [.Mu, .Alpha, .Theta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu]
  ]
theorem v2_34_pair : verseCount .Greek v2_34 = 121 ∧ verseTotal .Greek v2_34 = 16847 := ⟨rfl, rfl⟩

/-- Acts 23:28 (Pym 75, 8666). -/
def v2_35 : VerseOf .Greek := [
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Delta, .Iota],
    [.Eta, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_35_pair : verseCount .Greek v2_35 = 75 ∧ verseTotal .Greek v2_35 = 8666 := ⟨rfl, rfl⟩

/-- Acts 23:29 (Pym 84, 9527). -/
def v2_36 : VerseOf .Greek := [
    [.Omicron, .Nu],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Mu, .Alpha]
  ]
theorem v2_36_pair : verseCount .Greek v2_36 = 84 ∧ verseTotal .Greek v2_36 = 9527 := ⟨rfl, rfl⟩

/-- Acts 23:30 (Pym 110, 9511). -/
def v2_37 : VerseOf .Greek := [
    [.Mu, .Eta, .Nu, .Upsilon, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Pi, .Iota, .Beta, .Omicron, .Upsilon, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Xi, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_37_pair : verseCount .Greek v2_37 = 110 ∧ verseTotal .Greek v2_37 = 9511 := ⟨rfl, rfl⟩

/-- Acts 23:31 (Pym 95, 9610). -/
def v2_38 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Tau, .Epsilon, .Tau, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Nu, .Tau, .Iota, .Pi, .Alpha, .Tau, .Rho, .Iota, .Delta, .Alpha]
  ]
theorem v2_38_pair : verseCount .Greek v2_38 = 95 ∧ verseTotal .Greek v2_38 = 9610 := ⟨rfl, rfl⟩

/-- Acts 23:32 (Pym 73, 9112). -/
def v2_39 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Pi, .Pi, .Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Rho, .Chi, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Mu, .Beta, .Omicron, .Lambda, .Eta, .Nu]
  ]
theorem v2_39_pair : verseCount .Greek v2_39 = 73 ∧ verseTotal .Greek v2_39 = 9112 := ⟨rfl, rfl⟩

/-- Acts 23:33 (Pym 93, 9137). -/
def v2_40 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Lambda, .Eta, .Nu],
    [.Tau, .Omega],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_40_pair : verseCount .Greek v2_40 = 93 ∧ verseTotal .Greek v2_40 = 9137 := ⟨rfl, rfl⟩

/-- Acts 23:34 (Pym 70, 6254). -/
def v2_41 : VerseOf .Greek := [
    [.Alpha, .Nu, .Alpha, .Gamma, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Epsilon, .Rho, .Omega, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Theta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_41_pair : verseCount .Greek v2_41 = 70 ∧ verseTotal .Greek v2_41 = 6254 := ⟨rfl, rfl⟩

/-- Acts 23:35 (Pym 96, 13940). -/
def v2_42 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Phi, .Eta],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omega, .Nu, .Tau, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Rho, .Alpha, .Iota, .Tau, .Omega, .Rho, .Iota, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Omega, .Delta, .Omicron, .Upsilon],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_42_pair : verseCount .Greek v2_42 = 96 ∧ verseTotal .Greek v2_42 = 13940 := ⟨rfl, rfl⟩

/-- Acts 24:1 (Pym 123, 14907). -/
def v2_43 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Pi, .Epsilon, .Nu, .Tau, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Beta, .Eta],
    [.Omicron],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Rho, .Eta, .Tau, .Omicron, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon, .Rho, .Tau, .Upsilon, .Lambda, .Lambda, .Omicron, .Upsilon],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Nu, .Epsilon, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Omega],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon]
  ]
theorem v2_43_pair : verseCount .Greek v2_43 = 123 ∧ verseTotal .Greek v2_43 = 14907 := ⟨rfl, rfl⟩

/-- Acts 24:2 (Pym 129, 16688). -/
def v2_44 : VerseOf .Greek := [
    [.Kappa, .Lambda, .Eta, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Nu],
    [.Omicron],
    [.Tau, .Epsilon, .Rho, .Tau, .Upsilon, .Lambda, .Lambda, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .Rho, .Eta, .Nu, .Eta, .SigmaFinal],
    [.Tau, .Upsilon, .Gamma, .Chi, .Alpha, .Nu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Omicron, .Rho, .Theta, .Omega, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_44_pair : verseCount .Greek v2_44 = 129 ∧ verseTotal .Greek v2_44 = 16688 := ⟨rfl, rfl⟩

/-- Acts 24:3 (Pym 62, 7368). -/
def v2_45 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Eta],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Theta, .Alpha],
    [.Kappa, .Rho, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Epsilon],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_45_pair : verseCount .Greek v2_45 = 62 ∧ verseTotal .Greek v2_45 = 7368 := ⟨rfl, rfl⟩

/-- Acts 24:4 (Pym 67, 7501). -/
def v2_46 : VerseOf .Greek := [
    [.Iota, .Nu, .Alpha],
    [.Delta, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Epsilon, .Gamma, .Kappa, .Omicron, .Pi, .Tau, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Eta, .Mu, .Omega, .Nu],
    [.Sigma, .Upsilon, .Nu, .Tau, .Omicron, .Mu, .Omega, .SigmaFinal],
    [.Tau, .Eta],
    [.Sigma, .Eta],
    [.Epsilon, .Pi, .Iota, .Epsilon, .Iota, .Kappa, .Epsilon, .Iota, .Alpha]
  ]
theorem v2_46_pair : verseCount .Greek v2_46 = 67 ∧ verseTotal .Greek v2_46 = 7501 := ⟨rfl, rfl⟩

/-- Acts 24:5 (Pym 123, 16059). -/
def v2_47 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Lambda, .Omicron, .Iota, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Iota, .Nu, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Iota, .Kappa, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Sigma, .Tau, .Alpha, .Tau, .Eta, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v2_47_pair : verseCount .Greek v2_47 = 123 ∧ verseTotal .Greek v2_47 = 16059 := ⟨rfl, rfl⟩

/-- Acts 24:6 (Pym 46, 3301). -/
def v2_48 : VerseOf .Greek := [
    [.Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Beta, .Epsilon, .Beta, .Eta, .Lambda, .Omega, .Sigma, .Alpha, .Iota],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v2_48_pair : verseCount .Greek v2_48 = 46 ∧ verseTotal .Greek v2_48 = 3301 := ⟨rfl, rfl⟩

/-- Acts 24:8 (Pym 74, 10481). -/
def v2_49 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Eta, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Omega, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_49_pair : verseCount .Greek v2_49 = 74 ∧ verseTotal .Greek v2_49 = 10481 := ⟨rfl, rfl⟩

/-- Acts 24:9 (Pym 50, 6657). -/
def v2_50 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Pi, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Phi, .Alpha, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v2_50_pair : verseCount .Greek v2_50 = 50 ∧ verseTotal .Greek v2_50 = 6657 := ⟨rfl, rfl⟩

/-- Acts 24:10 (Pym 125, 17190). -/
def v2_51 : VerseOf .Greek := [
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omega, .Nu],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Epsilon],
    [.Kappa, .Rho, .Iota, .Tau, .Eta, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v2_51_pair : verseCount .Greek v2_51 = 125 ∧ verseTotal .Greek v2_51 = 17190 := ⟨rfl, rfl⟩

/-- Acts 24:11 (Pym 87, 9619). -/
def v2_52 : VerseOf .Greek := [
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Gamma, .Nu, .Omega, .Nu, .Alpha, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha],
    [.Alpha, .Phi],
    [.Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Kappa, .Upsilon, .Nu, .Eta, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu]
  ]
theorem v2_52_pair : verseCount .Greek v2_52 = 87 ∧ verseTotal .Greek v2_52 = 9619 := ⟨rfl, rfl⟩

/-- Acts 24:12 (Pym 101, 12414). -/
def v2_53 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Alpha],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .Nu]
  ]
theorem v2_53_pair : verseCount .Greek v2_53 = 101 ∧ verseTotal .Greek v2_53 = 12414 := ⟨rfl, rfl⟩

/-- Acts 24:13 (Pym 50, 5773). -/
def v2_54 : VerseOf .Greek := [
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Nu, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omega, .Nu],
    [.Nu, .Upsilon, .Nu, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_54_pair : verseCount .Greek v2_54 = 50 ∧ verseTotal .Greek v2_54 = 5773 := ⟨rfl, rfl⟩

/-- Acts 24:14 (Pym 133, 19149). -/
def v2_55 : VerseOf .Greek := [
    [.Omicron, .Mu, .Omicron, .Lambda, .Omicron, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Sigma, .Omicron, .Iota],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omega],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Tau, .Rho, .Omega, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega, .Nu],
    [.Pi, .Alpha, .Sigma, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Gamma, .Rho, .Alpha, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_55_pair : verseCount .Greek v2_55 = 133 ∧ verseTotal .Greek v2_55 = 19149 := ⟨rfl, rfl⟩

/-- Acts 24:15 (Pym 88, 9093). -/
def v2_56 : VerseOf .Greek := [
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Alpha],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Iota, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega, .Nu]
  ]
theorem v2_56_pair : verseCount .Greek v2_56 = 88 ∧ verseTotal .Greek v2_56 = 9093 := ⟨rfl, rfl⟩

/-- Acts 24:16 (Pym 80, 10727). -/
def v2_57 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Sigma, .Kappa, .Omega],
    [.Alpha, .Pi, .Rho, .Omicron, .Sigma, .Kappa, .Omicron, .Pi, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Iota, .Delta, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Pi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_57_pair : verseCount .Greek v2_57 = 80 ∧ verseTotal .Greek v2_57 = 10727 := ⟨rfl, rfl⟩

/-- Acts 24:17 (Pym 70, 7693). -/
def v2_58 : VerseOf .Greek := [
    [.Delta, .Iota],
    [.Epsilon, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Omega, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Eta, .Mu, .Omicron, .Sigma, .Upsilon, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Epsilon, .Theta, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Phi, .Omicron, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v2_58_pair : verseCount .Greek v2_58 = 70 ∧ verseTotal .Greek v2_58 = 7693 := ⟨rfl, rfl⟩

/-- Acts 24:18 (Pym 56, 7354). -/
def v2_59 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Mu, .Epsilon],
    [.Eta, .Gamma, .Nu, .Iota, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Omicron, .Chi, .Lambda, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Theta, .Omicron, .Rho, .Upsilon, .Beta, .Omicron, .Upsilon]
  ]
theorem v2_59_pair : verseCount .Greek v2_59 = 56 ∧ verseTotal .Greek v2_59 = 7354 := ⟨rfl, rfl⟩

/-- Acts 24:19 (Pym 77, 6099). -/
def v2_60 : VerseOf .Greek := [
    [.Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Chi, .Omicron, .Iota, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v2_60_pair : verseCount .Greek v2_60 = 77 ∧ verseTotal .Greek v2_60 = 6099 := ⟨rfl, rfl⟩

/-- Acts 24:20 (Pym 59, 7840). -/
def v2_61 : VerseOf .Greek := [
    [.Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Epsilon, .Iota, .Pi, .Alpha, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Tau, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Eta, .Mu, .Alpha],
    [.Sigma, .Tau, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Delta, .Rho, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_61_pair : verseCount .Greek v2_61 = 59 ∧ verseTotal .Greek v2_61 = 7840 := ⟨rfl, rfl⟩

/-- Acts 24:21 (Pym 90, 12917). -/
def v2_62 : VerseOf .Greek := [
    [.Eta],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Mu, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Phi, .Omega, .Nu, .Eta, .SigmaFinal],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Kappa, .Rho, .Alpha, .Xi, .Alpha],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_62_pair : verseCount .Greek v2_62 = 90 ∧ verseTotal .Greek v2_62 = 12917 := ⟨rfl, rfl⟩

/-- Acts 24:22 (Pym 104, 11694). -/
def v2_63 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Sigma, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omega, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Omicron, .Delta, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Omicron, .Tau, .Alpha, .Nu],
    [.Lambda, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Eta],
    [.Delta, .Iota, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Theta],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_63_pair : verseCount .Greek v2_63 = 104 ∧ verseTotal .Greek v2_63 = 11694 := ⟨rfl, rfl⟩

/-- Acts 24:23 (Pym 94, 13160). -/
def v2_64 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Chi, .Epsilon, .Iota, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu, .Alpha],
    [.Kappa, .Omega, .Lambda, .Upsilon, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Delta, .Iota, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_64_pair : verseCount .Greek v2_64 = 94 ∧ verseTotal .Greek v2_64 = 13160 := ⟨rfl, rfl⟩

/-- Acts 24:24 (Pym 137, 15259). -/
def v2_65 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Sigma, .Upsilon, .Nu],
    [.Delta, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Lambda, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Iota, .Delta, .Iota, .Alpha],
    [.Gamma, .Upsilon, .Nu, .Alpha, .Iota, .Kappa, .Iota],
    [.Omicron, .Upsilon, .Sigma, .Eta],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha],
    [.Mu, .Epsilon, .Tau, .Epsilon, .Pi, .Epsilon, .Mu, .Psi, .Alpha, .Tau, .Omicron],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .Nu],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v2_65_pair : verseCount .Greek v2_65 = 137 ∧ verseTotal .Greek v2_65 = 15259 := ⟨rfl, rfl⟩

/-- Acts 24:25 (Pym 151, 14247). -/
def v2_66 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Delta, .Iota, .Kappa, .Alpha, .Iota, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Rho, .Iota, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Mu, .Phi, .Omicron, .Beta, .Omicron, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Tau, .Omicron],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota, .Rho, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Epsilon]
  ]
theorem v2_66_pair : verseCount .Greek v2_66 = 151 ∧ verseTotal .Greek v2_66 = 14247 := ⟨rfl, rfl⟩

/-- Acts 24:26 (Pym 93, 12357). -/
def v2_67 : VerseOf .Greek := [
    [.Alpha, .Mu, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Omega, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Chi, .Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Omicron, .Theta, .Eta, .Sigma, .Epsilon, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Delta, .Iota, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Upsilon, .Kappa, .Nu, .Omicron, .Tau, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Pi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Omega, .Mu, .Iota, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omega]
  ]
theorem v2_67_pair : verseCount .Greek v2_67 = 93 ∧ verseTotal .Greek v2_67 = 12357 := ⟨rfl, rfl⟩

/-- Acts 24:27 (Pym 121, 11632). -/
def v2_68 : VerseOf .Greek := [
    [.Delta, .Iota, .Epsilon, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Eta, .Rho, .Omega, .Theta, .Epsilon, .Iota, .Sigma, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha, .Delta, .Omicron, .Chi, .Omicron, .Nu],
    [.Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Pi, .Omicron, .Rho, .Kappa, .Iota, .Omicron, .Nu],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Chi, .Alpha, .Rho, .Iota, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Xi],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Iota, .Pi, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Delta, .Epsilon, .Delta, .Epsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu]
  ]
theorem v2_68_pair : verseCount .Greek v2_68 = 121 ∧ verseTotal .Greek v2_68 = 11632 := ⟨rfl, rfl⟩

/-- Acts 25:1 (Pym 71, 6427). -/
def v2_69 : VerseOf .Greek := [
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Alpha],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Beta, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_69_pair : verseCount .Greek v2_69 = 71 ∧ verseTotal .Greek v2_69 = 6427 := ⟨rfl, rfl⟩

/-- Acts 25:2 (Pym 80, 11437). -/
def v2_70 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_70_pair : verseCount .Greek v2_70 = 80 ∧ verseTotal .Greek v2_70 = 11437 := ⟨rfl, rfl⟩

/-- Acts 25:3 (Pym 96, 10995). -/
def v2_71 : VerseOf .Greek := [
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Eta, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Upsilon, .Sigma, .Alpha, .Lambda, .Eta, .Mu],
    [.Epsilon, .Nu, .Epsilon, .Delta, .Rho, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Lambda, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu]
  ]
theorem v2_71_pair : verseCount .Greek v2_71 = 96 ∧ verseTotal .Greek v2_71 = 10995 := ⟨rfl, rfl⟩

/-- Acts 25:4 (Pym 86, 7384). -/
def v2_72 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Alpha, .Chi, .Epsilon, .Iota],
    [.Epsilon, .Kappa, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_72_pair : verseCount .Greek v2_72 = 86 ∧ verseTotal .Greek v2_72 = 7384 := ⟨rfl, rfl⟩

/-- Acts 25:5 (Pym 79, 10061). -/
def v2_73 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Tau, .Iota],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Iota],
    [.Alpha, .Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Tau, .Omega, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_73_pair : verseCount .Greek v2_73 = 79 ∧ verseTotal .Greek v2_73 = 10061 := ⟨rfl, rfl⟩

/-- Acts 25:6 (Pym 118, 11757). -/
def v2_74 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha, .Tau, .Rho, .Iota, .Psi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Kappa, .Tau, .Omega],
    [.Eta],
    [.Delta, .Epsilon, .Kappa, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota]
  ]
theorem v2_74_pair : verseCount .Greek v2_74 = 118 ∧ verseTotal .Greek v2_74 = 11757 := ⟨rfl, rfl⟩

/-- Acts 25:7 (Pym 126, 12778). -/
def v2_75 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Beta, .Epsilon, .Beta, .Eta, .Kappa, .Omicron, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Alpha, .Rho, .Epsilon, .Alpha],
    [.Alpha, .Iota, .Tau, .Iota, .Omega, .Mu, .Alpha, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Iota, .Sigma, .Chi, .Upsilon, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Delta, .Epsilon, .Iota, .Xi, .Alpha, .Iota]
  ]
theorem v2_75_pair : verseCount .Greek v2_75 = 126 ∧ verseTotal .Greek v2_75 = 12778 := ⟨rfl, rfl⟩

/-- Acts 25:8 (Pym 88, 11402). -/
def v2_76 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Nu, .Omicron, .Mu, .Omicron, .Nu],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Iota, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha],
    [.Tau, .Iota],
    [.Eta, .Mu, .Alpha, .Rho, .Tau, .Omicron, .Nu]
  ]
theorem v2_76_pair : verseCount .Greek v2_76 = 88 ∧ verseTotal .Greek v2_76 = 11402 := ⟨rfl, rfl⟩

/-- Acts 25:9 (Pym 117, 12607). -/
def v2_77 : VerseOf .Greek := [
    [.Omicron],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Theta, .Epsilon, .Lambda, .Omega, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Theta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron, .Kappa, .Rho, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Theta, .Epsilon, .Lambda, .Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Alpha, .Nu, .Alpha, .Beta, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Rho, .Iota, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi],
    [.Epsilon, .Mu, .Omicron, .Upsilon]
  ]
theorem v2_77_pair : verseCount .Greek v2_77 = 117 ∧ verseTotal .Greek v2_77 = 12607 := ⟨rfl, rfl⟩

/-- Acts 25:10 (Pym 107, 10787). -/
def v2_78 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Omicron, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omicron, .Upsilon],
    [.Mu, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Eta, .Delta, .Iota, .Kappa, .Eta, .Sigma, .Alpha],
    [.Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Upsilon],
    [.Kappa, .Alpha, .Lambda, .Lambda, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_78_pair : verseCount .Greek v2_78 = 107 ∧ verseTotal .Greek v2_78 = 10787 := ⟨rfl, rfl⟩

/-- Acts 25:11 (Pym 146, 14997). -/
def v2_79 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Delta, .Iota, .Kappa, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Chi, .Alpha],
    [.Tau, .Iota],
    [.Omicron, .Upsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omega, .Nu],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Tau, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Alpha, .Iota]
  ]
theorem v2_79_pair : verseCount .Greek v2_79 = 146 ∧ verseTotal .Greek v2_79 = 14997 := ⟨rfl, rfl⟩

/-- Acts 25:12 (Pym 81, 8107). -/
def v2_80 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Upsilon, .Mu, .Beta, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Sigma, .Eta]
  ]
theorem v2_80_pair : verseCount .Greek v2_80 = 81 ∧ verseTotal .Greek v2_80 = 8107 := ⟨rfl, rfl⟩

/-- Acts 25:13 (Pym 95, 8686). -/
def v2_81 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Rho, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha, .SigmaFinal],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Epsilon, .Rho, .Nu, .Iota, .Kappa, .Eta],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Epsilon, .Iota, .Alpha, .Nu],
    [.Alpha, .Sigma, .Pi, .Alpha, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .Nu]
  ]
theorem v2_81_pair : verseCount .Greek v2_81 = 95 ∧ verseTotal .Greek v2_81 = 8686 := ⟨rfl, rfl⟩

/-- Acts 25:14 (Pym 117, 12415). -/
def v2_82 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Epsilon, .Tau, .Rho, .Iota, .Beta, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota],
    [.Omicron],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota],
    [.Alpha, .Nu, .Epsilon, .Theta, .Epsilon, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Nu, .Eta, .Rho],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Lambda, .Epsilon, .Lambda, .Epsilon, .Iota, .Mu, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Phi, .Eta, .Lambda, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_82_pair : verseCount .Greek v2_82 = 117 ∧ verseTotal .Greek v2_82 = 12415 := ⟨rfl, rfl⟩

/-- Acts 25:15 (Pym 106, 11732). -/
def v2_83 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Epsilon, .Nu, .Epsilon, .Phi, .Alpha, .Nu, .Iota, .Sigma, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Epsilon, .Sigma, .Beta, .Upsilon, .Tau, .Epsilon, .Rho, .Omicron, .Iota],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Alpha, .Iota, .Tau, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Delta, .Iota, .Kappa, .Eta, .Nu]
  ]
theorem v2_83_pair : verseCount .Greek v2_83 = 106 ∧ verseTotal .Greek v2_83 = 11732 := ⟨rfl, rfl⟩

/-- Acts 25:16 (Pym 149, 16166). -/
def v2_84 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Theta, .Omicron, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Alpha, .Rho, .Iota, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Nu],
    [.Pi, .Rho, .Iota, .Nu],
    [.Eta],
    [.Omicron],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .Sigma, .Omega, .Pi, .Omicron, .Nu],
    [.Epsilon, .Chi, .Omicron, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Iota, .Alpha, .SigmaFinal],
    [.Lambda, .Alpha, .Beta, .Omicron, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Gamma, .Kappa, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_84_pair : verseCount .Greek v2_84 = 149 ∧ verseTotal .Greek v2_84 = 16166 := ⟨rfl, rfl⟩

/-- Acts 25:17 (Pym 96, 8091). -/
def v2_85 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon],
    [.Alpha, .Nu, .Alpha, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Theta, .Iota, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha],
    [.Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha]
  ]
theorem v2_85_pair : verseCount .Greek v2_85 = 96 ∧ verseTotal .Greek v2_85 = 8091 := ⟨rfl, rfl⟩

/-- Acts 25:18 (Pym 66, 8020). -/
def v2_86 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Omicron, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Upsilon, .Pi, .Epsilon, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omega, .Nu]
  ]
theorem v2_86_pair : verseCount .Greek v2_86 = 66 ∧ verseTotal .Greek v2_86 = 8020 := ⟨rfl, rfl⟩

/-- Acts 25:19 (Pym 100, 8977). -/
def v2_87 : VerseOf .Greek := [
    [.Zeta, .Eta, .Tau, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Delta, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Iota, .Sigma, .Iota, .Delta, .Alpha, .Iota, .Mu, .Omicron, .Nu, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Iota, .Nu, .Omicron, .SigmaFinal],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Epsilon, .Theta, .Nu, .Eta, .Kappa, .Omicron, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Phi, .Alpha, .Sigma, .Kappa, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Zeta, .Eta, .Nu]
  ]
theorem v2_87_pair : verseCount .Greek v2_87 = 100 ∧ verseTotal .Greek v2_87 = 8977 := ⟨rfl, rfl⟩

/-- Acts 25:20 (Pym 99, 10686). -/
def v2_88 : VerseOf .Greek := [
    [.Alpha, .Pi, .Omicron, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Gamma, .Omega],
    [.Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Zeta, .Eta, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Epsilon, .Iota],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Iota, .Tau, .Omicron],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Alpha],
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_88_pair : verseCount .Greek v2_88 = 99 ∧ verseTotal .Greek v2_88 = 10686 := ⟨rfl, rfl⟩

/-- Acts 25:21 (Pym 116, 14527). -/
def v2_89 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Rho, .Eta, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Gamma, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha],
    [.Tau, .Eta, .Rho, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Alpha, .Nu, .Alpha, .Pi, .Epsilon, .Mu, .Psi, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha]
  ]
theorem v2_89_pair : verseCount .Greek v2_89 = 116 ∧ verseTotal .Greek v2_89 = 14527 := ⟨rfl, rfl⟩

/-- Acts 25:22 (Pym 80, 10410). -/
def v2_90 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_90_pair : verseCount .Greek v2_90 = 80 ∧ verseTotal .Greek v2_90 = 10410 := ⟨rfl, rfl⟩

/-- Acts 25:23 (Pym 176, 20615). -/
def v2_91 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Pi, .Alpha, .Upsilon, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Epsilon, .Rho, .Nu, .Iota, .Kappa, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Phi, .Alpha, .Nu, .Tau, .Alpha, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Alpha, .Kappa, .Rho, .Omicron, .Alpha, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Epsilon],
    [.Chi, .Iota, .Lambda, .Iota, .Alpha, .Rho, .Chi, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Delta, .Rho, .Alpha, .Sigma, .Iota, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Epsilon, .Xi, .Omicron, .Chi, .Eta, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Eta, .Chi, .Theta, .Eta],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_91_pair : verseCount .Greek v2_91 = 176 ∧ verseTotal .Greek v2_91 = 20615 := ⟨rfl, rfl⟩

/-- Acts 25:24 (Pym 167, 18297). -/
def v2_92 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Omicron],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Mu, .Pi, .Alpha, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Pi, .Alpha, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Tau, .Upsilon, .Chi, .Omicron, .Nu],
    [.Mu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu, .Theta, .Alpha, .Delta, .Epsilon],
    [.Beta, .Omicron, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Eta],
    [.Delta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Zeta, .Eta, .Nu],
    [.Mu, .Eta, .Kappa, .Epsilon, .Tau, .Iota]
  ]
theorem v2_92_pair : verseCount .Greek v2_92 = 167 ∧ verseTotal .Greek v2_92 = 18297 := ⟨rfl, rfl⟩

/-- Acts 25:25 (Pym 99, 9567). -/
def v2_93 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Eta, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Chi, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Rho, .Iota, .Nu, .Alpha],
    [.Pi, .Epsilon, .Mu, .Pi, .Epsilon, .Iota, .Nu]
  ]
theorem v2_93_pair : verseCount .Greek v2_93 = 99 ∧ verseTotal .Greek v2_93 = 9567 := ⟨rfl, rfl⟩

/-- Acts 25:26 (Pym 123, 19428). -/
def v2_94 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Omicron, .Upsilon],
    [.Alpha, .Sigma, .Phi, .Alpha, .Lambda, .Epsilon, .SigmaFinal],
    [.Tau, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omega],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Chi, .Omega],
    [.Delta, .Iota, .Omicron],
    [.Pi, .Rho, .Omicron, .Eta, .Gamma, .Alpha, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Phi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Omicron, .Pi, .Omega, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Sigma, .Chi, .Omega],
    [.Tau, .Iota],
    [.Gamma, .Rho, .Alpha, .Psi, .Omega]
  ]
theorem v2_94_pair : verseCount .Greek v2_94 = 123 ∧ verseTotal .Greek v2_94 = 19428 := ⟨rfl, rfl⟩

/-- Acts 25:27 (Pym 61, 4466). -/
def v2_95 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Omicron, .Gamma, .Omicron, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Delta, .Omicron, .Kappa, .Epsilon, .Iota],
    [.Pi, .Epsilon, .Mu, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Sigma, .Eta, .Mu, .Alpha, .Nu, .Alpha, .Iota]
  ]
theorem v2_95_pair : verseCount .Greek v2_95 = 61 ∧ verseTotal .Greek v2_95 = 4466 := ⟨rfl, rfl⟩

/-- Acts 26:1 (Pym 94, 9503). -/
def v2_96 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Phi, .Eta],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Epsilon, .Pi, .Epsilon, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Sigma, .Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Tau, .Omicron]
  ]
theorem v2_96_pair : verseCount .Greek v2_96 = 94 ∧ verseTotal .Greek v2_96 = 9503 := ⟨rfl, rfl⟩

/-- Acts 26:2 (Pym 99, 9634). -/
def v2_97 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Omega, .Nu],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Eta, .Gamma, .Eta, .Mu, .Alpha, .Iota],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Alpha, .Kappa, .Alpha, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omega, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_97_pair : verseCount .Greek v2_97 = 99 ∧ verseTotal .Greek v2_97 = 9634 := ⟨rfl, rfl⟩

/-- Acts 26:3 (Pym 89, 12357). -/
def v2_98 : VerseOf .Greek := [
    [.Mu, .Alpha, .Lambda, .Iota, .Sigma, .Tau, .Alpha],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Eta, .Nu],
    [.Omicron, .Nu, .Tau, .Alpha],
    [.Sigma, .Epsilon],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Zeta, .Eta, .Tau, .Eta, .Mu, .Alpha, .Tau, .Omega, .Nu],
    [.Delta, .Iota, .Omicron],
    [.Delta, .Epsilon, .Omicron, .Mu, .Alpha, .Iota],
    [.Mu, .Alpha, .Kappa, .Rho, .Omicron, .Theta, .Upsilon, .Mu, .Omega, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Mu, .Omicron, .Upsilon]
  ]
theorem v2_98_pair : verseCount .Greek v2_98 = 89 ∧ verseTotal .Greek v2_98 = 12357 := ⟨rfl, rfl⟩

/-- Acts 26:4 (Pym 97, 10511). -/
def v2_99 : VerseOf .Greek := [
    [.Tau, .Eta, .Nu],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Beta, .Iota, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Epsilon, .Kappa],
    [.Nu, .Epsilon, .Omicron, .Tau, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Pi],
    [.Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Iota],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Iota, .Sigma, .Alpha, .Sigma, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota]
  ]
theorem v2_99_pair : verseCount .Greek v2_99 = 97 ∧ verseTotal .Greek v2_99 = 10511 := ⟨rfl, rfl⟩

/-- Acts 26:5 (Pym 103, 10500). -/
def v2_100 : VerseOf .Greek := [
    [.Pi, .Rho, .Omicron, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Alpha, .Nu, .Omega, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Alpha, .Nu],
    [.Theta, .Epsilon, .Lambda, .Omega, .Sigma, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Epsilon, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Kappa, .Rho, .Iota, .Beta, .Epsilon, .Sigma, .Tau, .Alpha, .Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Theta, .Rho, .Eta, .Sigma, .Kappa, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Zeta, .Eta, .Sigma, .Alpha],
    [.Phi, .Alpha, .Rho, .Iota, .Sigma, .Alpha, .Iota, .Omicron, .SigmaFinal]
  ]
theorem v2_100_pair : verseCount .Greek v2_100 = 103 ∧ verseTotal .Greek v2_100 = 10500 := ⟨rfl, rfl⟩

/-- Acts 26:6 (Pym 80, 7755). -/
def v2_101 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Nu, .Upsilon, .Nu],
    [.Epsilon, .Pi],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Pi, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Iota, .Alpha, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Eta, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha],
    [.Kappa, .Rho, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal]
  ]
theorem v2_101_pair : verseCount .Greek v2_101 = 80 ∧ verseTotal .Greek v2_101 = 7755 := ⟨rfl, rfl⟩

/-- Acts 26:7 (Pym 112, 10801). -/
def v2_102 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Nu],
    [.Tau, .Omicron],
    [.Delta, .Omega, .Delta, .Epsilon, .Kappa, .Alpha, .Phi, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha],
    [.Nu, .Upsilon, .Kappa, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Pi, .Iota, .Zeta, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Epsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Alpha, .Iota],
    [.Upsilon, .Pi, .Omicron],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon]
  ]
theorem v2_102_pair : verseCount .Greek v2_102 = 112 ∧ verseTotal .Greek v2_102 = 10801 := ⟨rfl, rfl⟩

/-- Acts 26:8 (Pym 45, 3550). -/
def v2_103 : VerseOf .Greek := [
    [.Tau, .Iota],
    [.Alpha, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Nu],
    [.Kappa, .Rho, .Iota, .Nu, .Epsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Epsilon, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Iota, .Rho, .Epsilon, .Iota]
  ]
theorem v2_103_pair : verseCount .Greek v2_103 = 45 ∧ verseTotal .Greek v2_103 = 3550 := ⟨rfl, rfl⟩

/-- Acts 26:9 (Pym 70, 8006). -/
def v2_104 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Delta, .Omicron, .Xi, .Alpha],
    [.Epsilon, .Mu, .Alpha, .Upsilon, .Tau, .Omega],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Alpha, .Zeta, .Omega, .Rho, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Iota, .Nu],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Alpha],
    [.Pi, .Rho, .Alpha, .Xi, .Alpha, .Iota]
  ]
theorem v2_104_pair : verseCount .Greek v2_104 = 70 ∧ verseTotal .Greek v2_104 = 8006 := ⟨rfl, rfl⟩

/-- Acts 26:10 (Pym 133, 17791). -/
def v2_105 : VerseOf .Greek := [
    [.Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha],
    [.Epsilon, .Nu],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Gamma, .Iota, .Omega, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Nu],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Kappa, .Alpha, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Kappa, .Lambda, .Epsilon, .Iota, .Sigma, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .Nu],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Nu, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Epsilon, .Gamma, .Kappa, .Alpha],
    [.Psi, .Eta, .Phi, .Omicron, .Nu]
  ]
theorem v2_105_pair : verseCount .Greek v2_105 = 133 ∧ verseTotal .Greek v2_105 = 17791 := ⟨rfl, rfl⟩

/-- Acts 26:11 (Pym 120, 15395). -/
def v2_106 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu, .Alpha, .Gamma, .Omega, .Gamma, .Alpha, .SigmaFinal],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Kappa, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Omega, .Rho, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Zeta, .Omicron, .Nu],
    [.Beta, .Lambda, .Alpha, .Sigma, .Phi, .Eta, .Mu, .Epsilon, .Iota, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Sigma, .Sigma, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Epsilon, .Mu, .Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Delta, .Iota, .Omega, .Kappa, .Omicron, .Nu],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Xi, .Omega],
    [.Pi, .Omicron, .Lambda, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_106_pair : verseCount .Greek v2_106 = 120 ∧ verseTotal .Greek v2_106 = 15395 := ⟨rfl, rfl⟩

/-- Acts 26:12 (Pym 68, 7888). -/
def v2_107 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Omicron, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Tau, .Rho, .Omicron, .Pi, .Eta, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Rho, .Chi, .Iota, .Epsilon, .Rho, .Epsilon, .Omega, .Nu]
  ]
theorem v2_107_pair : verseCount .Greek v2_107 = 68 ∧ verseTotal .Greek v2_107 = 7888 := ⟨rfl, rfl⟩

/-- Acts 26:13 (Pym 109, 12212). -/
def v2_108 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Sigma, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Omicron, .Delta, .Omicron, .Nu],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Omicron, .Theta, .Epsilon, .Nu],
    [.Upsilon, .Pi, .Epsilon, .Rho],
    [.Tau, .Eta, .Nu],
    [.Lambda, .Alpha, .Mu, .Pi, .Rho, .Omicron, .Tau, .Eta, .Tau, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Rho, .Iota, .Lambda, .Alpha, .Mu, .Psi, .Alpha, .Nu],
    [.Mu, .Epsilon],
    [.Phi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_108_pair : verseCount .Greek v2_108 = 109 ∧ verseTotal .Greek v2_108 = 12212 := ⟨rfl, rfl⟩

/-- Acts 26:14 (Pym 125, 14889). -/
def v2_109 : VerseOf .Greek := [
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Eta, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Phi, .Omega, .Nu, .Eta, .Nu],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Tau, .Eta],
    [.Epsilon, .Beta, .Rho, .Alpha, .Iota, .Delta, .Iota],
    [.Delta, .Iota, .Alpha, .Lambda, .Epsilon, .Kappa, .Tau, .Omega],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Sigma, .Alpha, .Omicron, .Upsilon, .Lambda],
    [.Tau, .Iota],
    [.Mu, .Epsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Kappa, .Epsilon, .Nu, .Tau, .Rho, .Alpha],
    [.Lambda, .Alpha, .Kappa, .Tau, .Iota, .Zeta, .Epsilon, .Iota, .Nu]
  ]
theorem v2_109_pair : verseCount .Greek v2_109 = 125 ∧ verseTotal .Greek v2_109 = 14889 := ⟨rfl, rfl⟩

/-- Acts 26:15 (Pym 57, 6532). -/
def v2_110 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Omega],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Pi, .Alpha],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Kappa, .Upsilon, .Rho, .Iota, .Epsilon],
    [.Omicron],
    [.Delta, .Epsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Nu],
    [.Sigma, .Upsilon],
    [.Delta, .Iota, .Omega, .Kappa, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_110_pair : verseCount .Greek v2_110 = 57 ∧ verseTotal .Greek v2_110 = 6532 := ⟨rfl, rfl⟩

/-- Acts 26:16 (Pym 115, 13687). -/
def v2_111 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Tau, .Eta, .Theta, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Delta, .Alpha, .SigmaFinal],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Omega, .Phi, .Theta, .Eta, .Nu],
    [.Sigma, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Chi, .Epsilon, .Iota, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Sigma, .Epsilon],
    [.Upsilon, .Pi, .Eta, .Rho, .Epsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Alpha],
    [.Omega, .Nu],
    [.Tau, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Omega, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Phi, .Theta, .Eta, .Sigma, .Omicron, .Mu, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota]
  ]
theorem v2_111_pair : verseCount .Greek v2_111 = 115 ∧ verseTotal .Greek v2_111 = 13687 := ⟨rfl, rfl⟩

/-- Acts 26:17 (Pym 56, 8046). -/
def v2_112 : VerseOf .Greek := [
    [.Epsilon, .Xi, .Alpha, .Iota, .Rho, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Sigma, .Epsilon],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Kappa],
    [.Tau, .Omega, .Nu],
    [.Epsilon, .Theta, .Nu, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Gamma, .Omega],
    [.Alpha, .Pi, .Omicron, .Sigma, .Tau, .Epsilon, .Lambda, .Lambda, .Omega],
    [.Sigma, .Epsilon]
  ]
theorem v2_112_pair : verseCount .Greek v2_112 = 56 ∧ verseTotal .Greek v2_112 = 8046 := ⟨rfl, rfl⟩

/-- Acts 26:18 (Pym 152, 18863). -/
def v2_113 : VerseOf .Greek := [
    [.Alpha, .Nu, .Omicron, .Iota, .Xi, .Alpha, .Iota],
    [.Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Sigma, .Kappa, .Omicron, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Omicron, .Upsilon, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Alpha, .Tau, .Alpha, .Nu, .Alpha],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Phi, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Mu, .Alpha, .Rho, .Tau, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Eta, .Rho, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Eta, .Gamma, .Iota, .Alpha, .Sigma, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Iota],
    [.Tau, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Epsilon, .Mu, .Epsilon]
  ]
theorem v2_113_pair : verseCount .Greek v2_113 = 152 ∧ verseTotal .Greek v2_113 = 18863 := ⟨rfl, rfl⟩

/-- Acts 26:19 (Pym 52, 4492). -/
def v2_114 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Eta, .Nu],
    [.Alpha, .Pi, .Epsilon, .Iota, .Theta, .Eta, .SigmaFinal],
    [.Tau, .Eta],
    [.Omicron, .Upsilon, .Rho, .Alpha, .Nu, .Iota, .Omega],
    [.Omicron, .Pi, .Tau, .Alpha, .Sigma, .Iota, .Alpha]
  ]
theorem v2_114_pair : verseCount .Greek v2_114 = 52 ∧ verseTotal .Greek v2_114 = 4492 := ⟨rfl, rfl⟩

/-- Acts 26:20 (Pym 153, 14718). -/
def v2_115 : VerseOf .Greek := [
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Delta, .Alpha, .Mu, .Alpha, .Sigma, .Kappa, .Omega],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Chi, .Omega, .Rho, .Alpha, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Rho, .Epsilon, .Phi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Theta, .Epsilon, .Omicron, .Nu],
    [.Alpha, .Xi, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Nu, .Omicron, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Rho, .Gamma, .Alpha],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
  ]
theorem v2_115_pair : verseCount .Greek v2_115 = 153 ∧ verseTotal .Greek v2_115 = 14718 := ⟨rfl, rfl⟩

/-- Acts 26:21 (Pym 64, 8180). -/
def v2_116 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Alpha],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Mu, .Epsilon],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omicron, .Iota],
    [.Sigma, .Upsilon, .Lambda, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Iota, .Epsilon, .Rho, .Omega],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Rho, .Omega, .Nu, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Chi, .Epsilon, .Iota, .Rho, .Iota, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_116_pair : verseCount .Greek v2_116 = 64 ∧ verseTotal .Greek v2_116 = 8180 := ⟨rfl, rfl⟩

/-- Acts 26:22 (Pym 147, 20339). -/
def v2_117 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Kappa, .Omicron, .Upsilon, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Upsilon, .Chi, .Omega, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Eta, .Kappa, .Alpha],
    [.Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Mu, .Iota, .Kappa, .Rho, .Omega],
    [.Tau, .Epsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Omega, .Nu],
    [.Tau, .Epsilon],
    [.Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omega, .Upsilon, .Sigma, .Eta, .SigmaFinal]
  ]
theorem v2_117_pair : verseCount .Greek v2_117 = 147 ∧ verseTotal .Greek v2_117 = 20339 := ⟨rfl, rfl⟩

/-- Acts 26:23 (Pym 85, 11900). -/
def v2_118 : VerseOf .Greek := [
    [.Epsilon, .Iota],
    [.Pi, .Alpha, .Theta, .Eta, .Tau, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Xi],
    [.Alpha, .Nu, .Alpha, .Sigma, .Tau, .Alpha, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omega, .Nu],
    [.Phi, .Omega, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Tau, .Epsilon],
    [.Lambda, .Alpha, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu]
  ]
theorem v2_118_pair : verseCount .Greek v2_118 = 85 ∧ verseTotal .Greek v2_118 = 11900 := ⟨rfl, rfl⟩

/-- Acts 26:24 (Pym 95, 10230). -/
def v2_119 : VerseOf .Greek := [
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Lambda, .Omicron, .Gamma, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Omicron],
    [.Phi, .Eta, .Sigma, .Tau, .Omicron, .SigmaFinal],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Eta],
    [.Tau, .Eta],
    [.Phi, .Omega, .Nu, .Eta],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Mu, .Alpha, .Iota, .Nu, .Eta],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Epsilon],
    [.Tau, .Alpha],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha],
    [.Sigma, .Epsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Alpha, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Tau, .Rho, .Epsilon, .Pi, .Epsilon, .Iota]
  ]
theorem v2_119_pair : verseCount .Greek v2_119 = 95 ∧ verseTotal .Greek v2_119 = 10230 := ⟨rfl, rfl⟩

/-- Acts 26:25 (Pym 80, 8396). -/
def v2_120 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Alpha, .Iota, .Nu, .Omicron, .Mu, .Alpha, .Iota],
    [.Phi, .Eta, .Sigma, .Iota, .Nu],
    [.Kappa, .Rho, .Alpha, .Tau, .Iota, .Sigma, .Tau, .Epsilon],
    [.Phi, .Eta, .Sigma, .Tau, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Alpha, .Lambda, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Sigma, .Omega, .Phi, .Rho, .Omicron, .Sigma, .Upsilon, .Nu, .Eta, .SigmaFinal],
    [.Rho, .Eta, .Mu, .Alpha, .Tau, .Alpha],
    [.Alpha, .Pi, .Omicron, .Phi, .Theta, .Epsilon, .Gamma, .Gamma, .Omicron, .Mu, .Alpha, .Iota]
  ]
theorem v2_120_pair : verseCount .Greek v2_120 = 80 ∧ verseTotal .Greek v2_120 = 8396 := ⟨rfl, rfl⟩

/-- Acts 26:26 (Pym 130, 14410). -/
def v2_121 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Sigma, .Tau, .Alpha, .Tau, .Alpha, .Iota],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Lambda, .Alpha, .Lambda, .Omega],
    [.Lambda, .Alpha, .Nu, .Theta, .Alpha, .Nu, .Epsilon, .Iota, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu],
    [.Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Theta, .Omicron, .Mu, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon],
    [.Gamma, .Alpha, .Rho],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Gamma, .Omega, .Nu, .Iota, .Alpha],
    [.Pi, .Epsilon, .Pi, .Rho, .Alpha, .Gamma, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron]
  ]
theorem v2_121_pair : verseCount .Greek v2_121 = 130 ∧ verseTotal .Greek v2_121 = 14410 := ⟨rfl, rfl⟩

/-- Acts 26:27 (Pym 52, 5657). -/
def v2_122 : VerseOf .Greek := [
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Omicron, .Iota, .Delta, .Alpha],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_122_pair : verseCount .Greek v2_122 = 52 ∧ verseTotal .Greek v2_122 = 5657 := ⟨rfl, rfl⟩

/-- Acts 26:28 (Pym 57, 5157). -/
def v2_123 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega],
    [.Mu, .Epsilon],
    [.Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Iota, .Alpha, .Nu, .Omicron, .Nu],
    [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .Iota]
  ]
theorem v2_123_pair : verseCount .Greek v2_123 = 57 ∧ verseTotal .Greek v2_123 = 5157 := ⟨rfl, rfl⟩

/-- Acts 26:29 (Pym 146, 18560). -/
def v2_124 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Xi, .Alpha, .Iota, .Mu, .Eta, .Nu],
    [.Alpha, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omega],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Gamma, .Alpha, .Lambda, .Omega],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Sigma, .Epsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Pi, .Omicron, .Iota, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Gamma, .Omega],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omega, .Nu]
  ]
theorem v2_124_pair : verseCount .Greek v2_124 = 146 ∧ verseTotal .Greek v2_124 = 18560 := ⟨rfl, rfl⟩

/-- Acts 26:30 (Pym 60, 5210). -/
def v2_125 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Sigma, .Tau, .Eta],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Omicron],
    [.Eta, .Gamma, .Epsilon, .Mu, .Omega, .Nu],
    [.Eta],
    [.Tau, .Epsilon],
    [.Beta, .Epsilon, .Rho, .Nu, .Iota, .Kappa, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Theta, .Eta, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_125_pair : verseCount .Greek v2_125 = 60 ∧ verseTotal .Greek v2_125 = 5210 := ⟨rfl, rfl⟩

/-- Acts 26:31 (Pym 93, 11179). -/
def v2_126 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Chi, .Omega, .Rho, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Omicron, .Upsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Eta],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Nu],
    [.Alpha, .Xi, .Iota, .Omicron, .Nu],
    [.Tau, .Iota],
    [.Pi, .Rho, .Alpha, .Sigma, .Sigma, .Epsilon, .Iota],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal]
  ]
theorem v2_126_pair : verseCount .Greek v2_126 = 93 ∧ verseTotal .Greek v2_126 = 11179 := ⟨rfl, rfl⟩

/-- Acts 26:32 (Pym 73, 8930). -/
def v2_127 : VerseOf .Greek := [
    [.Alpha, .Gamma, .Rho, .Iota, .Pi, .Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omega],
    [.Phi, .Eta, .Sigma, .Tau, .Omega],
    [.Epsilon, .Phi, .Eta],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Lambda, .Upsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Epsilon, .Delta, .Upsilon, .Nu, .Alpha, .Tau, .Omicron],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota],
    [.Mu, .Eta],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Epsilon, .Kappa, .Lambda, .Eta, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha]
  ]
theorem v2_127_pair : verseCount .Greek v2_127 = 73 ∧ verseTotal .Greek v2_127 = 8930 := ⟨rfl, rfl⟩

/-- Acts 27:1 (Pym 121, 13618). -/
def v2_128 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Rho, .Iota, .Theta, .Eta],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron, .Pi, .Lambda, .Epsilon, .Iota, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Tau, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Iota, .Delta, .Omicron, .Upsilon, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Iota, .Nu, .Alpha, .SigmaFinal],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Iota, .Omicron, .Upsilon, .Lambda, .Iota, .Omega],
    [.Sigma, .Pi, .Epsilon, .Iota, .Rho, .Eta, .SigmaFinal],
    [.Sigma, .Epsilon, .Beta, .Alpha, .Sigma, .Tau, .Eta, .SigmaFinal]
  ]
theorem v2_128_pair : verseCount .Greek v2_128 = 121 ∧ verseTotal .Greek v2_128 = 13618 := ⟨rfl, rfl⟩

/-- Acts 27:2 (Pym 118, 13674). -/
def v2_129 : VerseOf .Greek := [
    [.Epsilon, .Pi, .Iota, .Beta, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Alpha, .Delta, .Rho, .Alpha, .Mu, .Upsilon, .Tau, .Tau, .Eta, .Nu, .Omega],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Sigma, .Upsilon, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Rho, .Chi, .Omicron, .Upsilon],
    [.Mu, .Alpha, .Kappa, .Epsilon, .Delta, .Omicron, .Nu, .Omicron, .SigmaFinal],
    [.Theta, .Epsilon, .Sigma, .Sigma, .Alpha, .Lambda, .Omicron, .Nu, .Iota, .Kappa, .Epsilon, .Omega, .SigmaFinal]
  ]
theorem v2_129_pair : verseCount .Greek v2_129 = 118 ∧ verseTotal .Greek v2_129 = 13674 := ⟨rfl, rfl⟩

/-- Acts 27:3 (Pym 115, 17435). -/
def v2_130 : VerseOf .Greek := [
    [.Tau, .Eta],
    [.Tau, .Epsilon],
    [.Epsilon, .Tau, .Epsilon, .Rho, .Alpha],
    [.Kappa, .Alpha, .Tau, .Eta, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Iota, .Delta, .Omega, .Nu, .Alpha],
    [.Phi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omega, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Omicron],
    [.Iota, .Omicron, .Upsilon, .Lambda, .Iota, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Chi, .Rho, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Epsilon, .Psi, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Epsilon, .Nu, .Tau, .Iota],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Lambda, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Upsilon, .Chi, .Epsilon, .Iota, .Nu]
  ]
theorem v2_130_pair : verseCount .Greek v2_130 = 115 ∧ verseTotal .Greek v2_130 = 17435 := ⟨rfl, rfl⟩

/-- Acts 27:4 (Pym 69, 6998). -/
def v2_131 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Alpha, .Nu, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Upsilon, .Pi, .Rho, .Omicron, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_131_pair : verseCount .Greek v2_131 = 69 ∧ verseTotal .Greek v2_131 = 6998 := ⟨rfl, rfl⟩

/-- Acts 27:5 (Pym 79, 7152). -/
def v2_132 : VerseOf .Greek := [
    [.Tau, .Omicron],
    [.Tau, .Epsilon],
    [.Pi, .Epsilon, .Lambda, .Alpha, .Gamma, .Omicron, .SigmaFinal],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Iota, .Lambda, .Iota, .Kappa, .Iota, .Alpha, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Mu, .Phi, .Upsilon, .Lambda, .Iota, .Alpha, .Nu],
    [.Delta, .Iota, .Alpha, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Upsilon, .Rho, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Lambda, .Upsilon, .Kappa, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_132_pair : verseCount .Greek v2_132 = 79 ∧ verseTotal .Greek v2_132 = 7152 := ⟨rfl, rfl⟩

/-- Acts 27:6 (Pym 80, 6652). -/
def v2_133 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota],
    [.Epsilon, .Upsilon, .Rho, .Omega, .Nu],
    [.Omicron],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Iota, .Nu, .Omicron, .Nu],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Iota, .Tau, .Alpha, .Lambda, .Iota, .Alpha, .Nu],
    [.Epsilon, .Nu, .Epsilon, .Beta, .Iota, .Beta, .Alpha, .Sigma, .Epsilon, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron]
  ]
theorem v2_133_pair : verseCount .Greek v2_133 = 80 ∧ verseTotal .Greek v2_133 = 6652 := ⟨rfl, rfl⟩

/-- Acts 27:7 (Pym 120, 11149). -/
def v2_134 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Iota, .Kappa, .Alpha, .Nu, .Alpha, .Iota, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Iota, .SigmaFinal],
    [.Beta, .Rho, .Alpha, .Delta, .Upsilon, .Pi, .Lambda, .Omicron, .Omicron, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Nu, .Iota, .Delta, .Omicron, .Nu],
    [.Mu, .Eta],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Omega, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Epsilon, .Pi, .Lambda, .Epsilon, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Eta, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Sigma, .Alpha, .Lambda, .Mu, .Omega, .Nu, .Eta, .Nu]
  ]
theorem v2_134_pair : verseCount .Greek v2_134 = 120 ∧ verseTotal .Greek v2_134 = 11149 := ⟨rfl, rfl⟩

/-- Acts 27:8 (Pym 86, 7132). -/
def v2_135 : VerseOf .Greek := [
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Iota, .Mu, .Epsilon, .Nu, .Alpha, .SigmaFinal],
    [.Omega],
    [.Epsilon, .Gamma, .Gamma, .Upsilon, .SigmaFinal],
    [.Eta, .Nu],
    [.Pi, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Lambda, .Alpha, .Sigma, .Alpha, .Iota, .Alpha]
  ]
theorem v2_135_pair : verseCount .Greek v2_135 = 86 ∧ verseTotal .Greek v2_135 = 7132 := ⟨rfl, rfl⟩

/-- Acts 27:9 (Pym 104, 9267). -/
def v2_136 : VerseOf .Greek := [
    [.Iota, .Kappa, .Alpha, .Nu, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Chi, .Rho, .Omicron, .Nu, .Omicron, .Upsilon],
    [.Delta, .Iota, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Eta, .Delta, .Eta],
    [.Epsilon, .Pi, .Iota, .Sigma, .Phi, .Alpha, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Nu, .Eta, .Sigma, .Tau, .Epsilon, .Iota, .Alpha, .Nu],
    [.Eta, .Delta, .Eta],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Eta, .Lambda, .Upsilon, .Theta, .Epsilon, .Nu, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Eta, .Nu, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_136_pair : verseCount .Greek v2_136 = 104 ∧ verseTotal .Greek v2_136 = 9267 := ⟨rfl, rfl⟩

/-- Acts 27:10 (Pym 120, 17663). -/
def v2_137 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Theta, .Epsilon, .Omega, .Rho, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Upsilon, .Beta, .Rho, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Zeta, .Eta, .Mu, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon],
    [.Mu, .Omicron, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Rho, .Tau, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Alpha, .Lambda, .Lambda, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Psi, .Upsilon, .Chi, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Sigma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Lambda, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_137_pair : verseCount .Greek v2_137 = 120 ∧ verseTotal .Greek v2_137 = 17663 := ⟨rfl, rfl⟩

/-- Acts 27:11 (Pym 77, 9574). -/
def v2_138 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Tau, .Omega],
    [.Kappa, .Upsilon, .Beta, .Epsilon, .Rho, .Nu, .Eta, .Tau, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega],
    [.Nu, .Alpha, .Upsilon, .Kappa, .Lambda, .Eta, .Rho, .Omega],
    [.Mu, .Alpha, .Lambda, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Epsilon, .Tau, .Omicron],
    [.Eta],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Upsilon, .Pi, .Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_138_pair : verseCount .Greek v2_138 = 77 ∧ verseTotal .Greek v2_138 = 9574 := ⟨rfl, rfl⟩

/-- Acts 27:12 (Pym 177, 17704). -/
def v2_139 : VerseOf .Greek := [
    [.Alpha, .Nu, .Epsilon, .Upsilon, .Theta, .Epsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Lambda, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .Mu, .Alpha, .Sigma, .Iota, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Nu],
    [.Alpha, .Nu, .Alpha, .Chi, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Epsilon, .Iota],
    [.Pi, .Omega, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Iota, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Tau, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Phi, .Omicron, .Iota, .Nu, .Iota, .Kappa, .Alpha],
    [.Pi, .Alpha, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .Mu, .Alpha, .Sigma, .Alpha, .Iota],
    [.Lambda, .Iota, .Mu, .Epsilon, .Nu, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Beta, .Lambda, .Epsilon, .Pi, .Omicron, .Nu, .Tau, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Lambda, .Iota, .Beta, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Chi, .Omega, .Rho, .Omicron, .Nu]
  ]
theorem v2_139_pair : verseCount .Greek v2_139 = 177 ∧ verseTotal .Greek v2_139 = 17704 := ⟨rfl, rfl⟩

/-- Acts 27:13 (Pym 84, 8748). -/
def v2_140 : VerseOf .Greek := [
    [.Upsilon, .Pi, .Omicron, .Pi, .Nu, .Epsilon, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Delta, .Omicron, .Xi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Theta, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Epsilon, .Kappa, .Rho, .Alpha, .Tau, .Eta, .Kappa, .Epsilon, .Nu, .Alpha, .Iota],
    [.Alpha, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Sigma, .Omicron, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Kappa, .Rho, .Eta, .Tau, .Eta, .Nu]
  ]
theorem v2_140_pair : verseCount .Greek v2_140 = 84 ∧ verseTotal .Greek v2_140 = 8748 := ⟨rfl, rfl⟩

/-- Acts 27:14 (Pym 60, 8205). -/
def v2_141 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau],
    [.Omicron, .Upsilon],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Beta, .Alpha, .Lambda, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Tau],
    [.Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omicron, .SigmaFinal],
    [.Tau, .Upsilon, .Phi, .Omega, .Nu, .Iota, .Kappa, .Omicron, .SigmaFinal],
    [.Omicron],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Alpha, .Kappa, .Upsilon, .Lambda, .Omega, .Nu]
  ]
theorem v2_141_pair : verseCount .Greek v2_141 = 60 ∧ verseTotal .Greek v2_141 = 8205 := ⟨rfl, rfl⟩

/-- Acts 27:15 (Pym 76, 8725). -/
def v2_142 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Nu, .Alpha, .Rho, .Pi, .Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Eta],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Omicron, .Phi, .Theta, .Alpha, .Lambda, .Mu, .Epsilon, .Iota, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Nu, .Epsilon, .Mu, .Omega],
    [.Epsilon, .Pi, .Iota, .Delta, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Theta, .Alpha]
  ]
theorem v2_142_pair : verseCount .Greek v2_142 = 76 ∧ verseTotal .Greek v2_142 = 8725 := ⟨rfl, rfl⟩

/-- Acts 27:16 (Pym 79, 7596). -/
def v2_143 : VerseOf .Greek := [
    [.Nu, .Eta, .Sigma, .Iota, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota],
    [.Upsilon, .Pi, .Omicron, .Delta, .Rho, .Alpha, .Mu, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Upsilon, .Delta, .Alpha],
    [.Iota, .Sigma, .Chi, .Upsilon, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Mu, .Omicron, .Lambda, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Rho, .Alpha, .Tau, .Epsilon, .Iota, .SigmaFinal],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Phi, .Eta, .SigmaFinal]
  ]
theorem v2_143_pair : verseCount .Greek v2_143 = 79 ∧ verseTotal .Greek v2_143 = 7596 := ⟨rfl, rfl⟩

/-- Acts 27:17 (Pym 111, 16143). -/
def v2_144 : VerseOf .Greek := [
    [.Eta, .Nu],
    [.Alpha, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Beta, .Omicron, .Eta, .Theta, .Epsilon, .Iota, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Chi, .Rho, .Omega, .Nu, .Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron, .Zeta, .Omega, .Nu, .Nu, .Upsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Mu, .Eta],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Upsilon, .Rho, .Tau, .Iota, .Nu],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Sigma, .Omega, .Sigma, .Iota, .Nu],
    [.Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Phi, .Epsilon, .Rho, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v2_144_pair : verseCount .Greek v2_144 = 111 ∧ verseTotal .Greek v2_144 = 16143 := ⟨rfl, rfl⟩

/-- Acts 27:18 (Pym 47, 6280). -/
def v2_145 : VerseOf .Greek := [
    [.Sigma, .Phi, .Omicron, .Delta, .Rho, .Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Chi, .Epsilon, .Iota, .Mu, .Alpha, .Zeta, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Tau, .Eta],
    [.Epsilon, .Xi, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Beta, .Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Pi, .Omicron, .Iota, .Omicron, .Upsilon, .Nu, .Tau, .Omicron]
  ]
theorem v2_145_pair : verseCount .Greek v2_145 = 47 ∧ verseTotal .Greek v2_145 = 6280 := ⟨rfl, rfl⟩

/-- Acts 27:19 (Pym 45, 6185). -/
def v2_146 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta],
    [.Tau, .Rho, .Iota, .Tau, .Eta],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Chi, .Epsilon, .Iota, .Rho, .Epsilon, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Epsilon, .Upsilon, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Epsilon, .Rho, .Rho, .Iota, .Psi, .Alpha, .Nu]
  ]
theorem v2_146_pair : verseCount .Greek v2_146 = 45 ∧ verseTotal .Greek v2_146 = 6185 := ⟨rfl, rfl⟩

/-- Acts 27:20 (Pym 120, 13209). -/
def v2_147 : VerseOf .Greek := [
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Mu, .Eta, .Tau, .Epsilon],
    [.Alpha, .Sigma, .Tau, .Rho, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota, .Phi, .Alpha, .Iota, .Nu, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Mu, .Omega, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Omicron, .Upsilon, .Kappa],
    [.Omicron, .Lambda, .Iota, .Gamma, .Omicron, .Upsilon],
    [.Epsilon, .Pi, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Eta, .Rho, .Epsilon, .Iota, .Tau, .Omicron],
    [.Epsilon, .Lambda, .Pi, .Iota, .SigmaFinal],
    [.Pi, .Alpha, .Sigma, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Sigma, .Omega, .Zeta, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal]
  ]
theorem v2_147_pair : verseCount .Greek v2_147 = 120 ∧ verseTotal .Greek v2_147 = 13209 := ⟨rfl, rfl⟩

/-- Acts 27:21 (Pym 149, 16280). -/
def v2_148 : VerseOf .Greek := [
    [.Pi, .Omicron, .Lambda, .Lambda, .Eta, .SigmaFinal],
    [.Tau, .Epsilon],
    [.Alpha, .Sigma, .Iota, .Tau, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Omicron, .Upsilon, .Sigma, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Sigma, .Tau, .Alpha, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Nu],
    [.Mu, .Epsilon, .Sigma, .Omega],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Epsilon, .Delta, .Epsilon, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Omega],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Iota, .Theta, .Alpha, .Rho, .Chi, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Omicron, .Iota],
    [.Mu, .Eta],
    [.Alpha, .Nu, .Alpha, .Gamma, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Rho, .Eta, .Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Rho, .Delta, .Eta, .Sigma, .Alpha, .Iota],
    [.Tau, .Epsilon],
    [.Tau, .Eta, .Nu],
    [.Upsilon, .Beta, .Rho, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Eta, .Nu],
    [.Zeta, .Eta, .Mu, .Iota, .Alpha, .Nu]
  ]
theorem v2_148_pair : verseCount .Greek v2_148 = 149 ∧ verseTotal .Greek v2_148 = 16280 := ⟨rfl, rfl⟩

/-- Acts 27:22 (Pym 73, 9706). -/
def v2_149 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Nu, .Upsilon, .Nu],
    [.Pi, .Alpha, .Rho, .Alpha, .Iota, .Nu, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Nu],
    [.Alpha, .Pi, .Omicron, .Beta, .Omicron, .Lambda, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Psi, .Upsilon, .Chi, .Eta, .SigmaFinal],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Mu, .Iota, .Alpha],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Epsilon, .Xi],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Pi, .Lambda, .Eta, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon]
  ]
theorem v2_149_pair : verseCount .Greek v2_149 = 73 ∧ verseTotal .Greek v2_149 = 9706 := ⟨rfl, rfl⟩

/-- Acts 27:23 (Pym 56, 7583). -/
def v2_150 : VerseOf .Greek := [
    [.Pi, .Alpha, .Rho, .Epsilon, .Sigma, .Tau, .Eta],
    [.Gamma, .Alpha, .Rho],
    [.Mu, .Omicron, .Iota],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta],
    [.Tau, .Eta],
    [.Nu, .Upsilon, .Kappa, .Tau, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Omicron, .Upsilon],
    [.Epsilon, .Iota, .Mu, .Iota],
    [.Omega],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Tau, .Rho, .Epsilon, .Upsilon, .Omega],
    [.Alpha, .Gamma, .Gamma, .Epsilon, .Lambda, .Omicron, .SigmaFinal]
  ]
theorem v2_150_pair : verseCount .Greek v2_150 = 56 ∧ verseTotal .Greek v2_150 = 7583 := ⟨rfl, rfl⟩

/-- Acts 27:24 (Pym 89, 9561). -/
def v2_151 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Mu, .Eta],
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Epsilon],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Iota],
    [.Sigma, .Epsilon],
    [.Delta, .Epsilon, .Iota],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Tau, .Eta, .Nu, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Iota, .Delta, .Omicron, .Upsilon],
    [.Kappa, .Epsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Alpha, .Iota],
    [.Sigma, .Omicron, .Iota],
    [.Omicron],
    [.Theta, .Epsilon, .Omicron, .SigmaFinal],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Lambda, .Epsilon, .Omicron, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Sigma, .Omicron, .Upsilon]
  ]
theorem v2_151_pair : verseCount .Greek v2_151 = 89 ∧ verseTotal .Greek v2_151 = 9561 := ⟨rfl, rfl⟩

/-- Acts 27:25 (Pym 69, 9452). -/
def v2_152 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal],
    [.Pi, .Iota, .Sigma, .Tau, .Epsilon, .Upsilon, .Omega],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Omicron, .Tau, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Alpha, .Iota],
    [.Kappa, .Alpha, .Theta],
    [.Omicron, .Nu],
    [.Tau, .Rho, .Omicron, .Pi, .Omicron, .Nu],
    [.Lambda, .Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Tau, .Alpha, .Iota],
    [.Mu, .Omicron, .Iota]
  ]
theorem v2_152_pair : verseCount .Greek v2_152 = 69 ∧ verseTotal .Greek v2_152 = 9452 := ⟨rfl, rfl⟩

/-- Acts 27:26 (Pym 29, 1606). -/
def v2_153 : VerseOf .Greek := [
    [.Epsilon, .Iota, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Delta, .Epsilon, .Iota],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v2_153_pair : verseCount .Greek v2_153 = 29 ∧ verseTotal .Greek v2_153 = 1606 := ⟨rfl, rfl⟩

/-- Acts 27:27 (Pym 114, 14755). -/
def v2_154 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Alpha, .Iota, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta],
    [.Nu, .Upsilon, .Xi],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Phi, .Epsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omega, .Nu],
    [.Eta, .Mu, .Omega, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Alpha, .Delta, .Rho, .Iota, .Alpha],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Mu, .Epsilon, .Sigma, .Omicron, .Nu],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Upsilon, .Kappa, .Tau, .Omicron, .SigmaFinal],
    [.Upsilon, .Pi, .Epsilon, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Omicron, .Iota],
    [.Nu, .Alpha, .Upsilon, .Tau, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Alpha, .Gamma, .Epsilon, .Iota, .Nu],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Chi, .Omega, .Rho, .Alpha, .Nu]
  ]
theorem v2_154_pair : verseCount .Greek v2_154 = 114 ∧ verseTotal .Greek v2_154 = 14755 := ⟨rfl, rfl⟩

/-- Acts 27:28 (Pym 89, 7963). -/
def v2_155 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Beta, .Omicron, .Lambda, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Rho, .Gamma, .Upsilon, .Iota, .Alpha, .SigmaFinal],
    [.Epsilon, .Iota, .Kappa, .Omicron, .Sigma, .Iota],
    [.Beta, .Rho, .Alpha, .Chi, .Upsilon],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Alpha, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Alpha, .Lambda, .Iota, .Nu],
    [.Beta, .Omicron, .Lambda, .Iota, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu],
    [.Omicron, .Rho, .Gamma, .Upsilon, .Iota, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon, .Kappa, .Alpha, .Pi, .Epsilon, .Nu, .Tau, .Epsilon]
  ]
theorem v2_155_pair : verseCount .Greek v2_155 = 89 ∧ verseTotal .Greek v2_155 = 7963 := ⟨rfl, rfl⟩

/-- Acts 27:29 (Pym 96, 11969). -/
def v2_156 : VerseOf .Greek := [
    [.Phi, .Omicron, .Beta, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Mu, .Eta],
    [.Pi, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Tau, .Alpha],
    [.Tau, .Rho, .Alpha, .Chi, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Sigma, .Omega, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Kappa],
    [.Pi, .Rho, .Upsilon, .Mu, .Nu, .Eta, .SigmaFinal],
    [.Rho, .Iota, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Gamma, .Kappa, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Alpha, .SigmaFinal],
    [.Eta, .Upsilon, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Gamma, .Epsilon, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota]
  ]
theorem v2_156_pair : verseCount .Greek v2_156 = 96 ∧ verseTotal .Greek v2_156 = 11969 := ⟨rfl, rfl⟩

/-- Acts 27:30 (Pym 116, 17268). -/
def v2_157 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Nu, .Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Zeta, .Eta, .Tau, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Phi, .Upsilon, .Gamma, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Chi, .Alpha, .Lambda, .Alpha, .Sigma, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Sigma, .Kappa, .Alpha, .Phi, .Eta, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Alpha, .Sigma, .Epsilon, .Iota],
    [.Omega, .SigmaFinal],
    [.Epsilon, .Kappa],
    [.Pi, .Rho, .Omega, .Rho, .Eta, .SigmaFinal],
    [.Alpha, .Gamma, .Kappa, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Epsilon, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Epsilon, .Iota, .Nu]
  ]
theorem v2_157_pair : verseCount .Greek v2_157 = 116 ∧ verseTotal .Greek v2_157 = 17268 := ⟨rfl, rfl⟩

/-- Acts 27:31 (Pym 91, 13525). -/
def v2_158 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Epsilon, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Tau, .Omega],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Alpha, .Nu],
    [.Mu, .Eta],
    [.Omicron, .Upsilon, .Tau, .Omicron, .Iota],
    [.Mu, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Upsilon, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Omicron, .Upsilon],
    [.Delta, .Upsilon, .Nu, .Alpha, .Sigma, .Theta, .Epsilon]
  ]
theorem v2_158_pair : verseCount .Greek v2_158 = 91 ∧ verseTotal .Greek v2_158 = 13525 := ⟨rfl, rfl⟩

/-- Acts 27:32 (Pym 64, 7815). -/
def v2_159 : VerseOf .Greek := [
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Alpha, .Pi, .Epsilon, .Kappa, .Omicron, .Psi, .Alpha, .Nu],
    [.Omicron, .Iota],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Alpha, .Iota],
    [.Tau, .Alpha],
    [.Sigma, .Chi, .Omicron, .Iota, .Nu, .Iota, .Alpha],
    [.Tau, .Eta, .SigmaFinal],
    [.Sigma, .Kappa, .Alpha, .Phi, .Eta, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Alpha, .Sigma, .Alpha, .Nu],
    [.Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Epsilon, .Kappa, .Pi, .Epsilon, .Sigma, .Epsilon, .Iota, .Nu]
  ]
theorem v2_159_pair : verseCount .Greek v2_159 = 64 ∧ verseTotal .Greek v2_159 = 7815 := ⟨rfl, rfl⟩

/-- Acts 27:33 (Pym 149, 12153). -/
def v2_160 : VerseOf .Greek := [
    [.Alpha, .Chi, .Rho, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Upsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Eta, .Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Nu],
    [.Gamma, .Iota, .Nu, .Epsilon, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Iota],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Tau, .Epsilon, .Sigma, .Sigma, .Alpha, .Rho, .Epsilon, .Sigma, .Kappa, .Alpha, .Iota, .Delta, .Epsilon, .Kappa, .Alpha, .Tau, .Eta, .Nu],
    [.Sigma, .Eta, .Mu, .Epsilon, .Rho, .Omicron, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Iota, .Tau, .Omicron, .Iota],
    [.Delta, .Iota, .Alpha, .Tau, .Epsilon, .Lambda, .Epsilon, .Iota, .Tau, .Epsilon],
    [.Mu, .Eta, .Theta, .Epsilon, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Beta, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota]
  ]
theorem v2_160_pair : verseCount .Greek v2_160 = 149 ∧ verseTotal .Greek v2_160 = 12153 := ⟨rfl, rfl⟩

/-- Acts 27:34 (Pym 109, 13750). -/
def v2_161 : VerseOf .Greek := [
    [.Delta, .Iota, .Omicron],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Alpha, .Lambda, .Omega],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Mu, .Epsilon, .Tau, .Alpha, .Lambda, .Alpha, .Beta, .Epsilon, .Iota, .Nu],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .SigmaFinal],
    [.Upsilon, .Mu, .Epsilon, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Upsilon, .Mu, .Omega, .Nu],
    [.Theta, .Rho, .Iota, .Xi],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Kappa, .Epsilon, .Phi, .Alpha, .Lambda, .Eta, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v2_161_pair : verseCount .Greek v2_161 = 109 ∧ verseTotal .Greek v2_161 = 13750 := ⟨rfl, rfl⟩

/-- Acts 27:35 (Pym 77, 10192). -/
def v2_162 : VerseOf .Greek := [
    [.Epsilon, .Iota, .Pi, .Alpha, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Alpha, .Upsilon, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Lambda, .Alpha, .Beta, .Omega, .Nu],
    [.Alpha, .Rho, .Tau, .Omicron, .Nu],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Nu, .Omega, .Pi, .Iota, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Lambda, .Alpha, .Sigma, .Alpha, .SigmaFinal],
    [.Eta, .Rho, .Xi, .Alpha, .Tau, .Omicron],
    [.Epsilon, .Sigma, .Theta, .Iota, .Epsilon, .Iota, .Nu]
  ]
theorem v2_162_pair : verseCount .Greek v2_162 = 77 ∧ verseTotal .Greek v2_162 = 10192 := ⟨rfl, rfl⟩

/-- Acts 27:36 (Pym 50, 4850). -/
def v2_163 : VerseOf .Greek := [
    [.Epsilon, .Upsilon, .Theta, .Upsilon, .Mu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal]
  ]
theorem v2_163_pair : verseCount .Greek v2_163 = 50 ∧ verseTotal .Greek v2_163 = 4850 := ⟨rfl, rfl⟩

/-- Acts 27:37 (Pym 50, 5192). -/
def v2_164 : VerseOf .Greek := [
    [.Eta, .Mu, .Epsilon, .Theta, .Alpha],
    [.Delta, .Epsilon],
    [.Alpha, .Iota],
    [.Pi, .Alpha, .Sigma, .Alpha, .Iota],
    [.Psi, .Upsilon, .Chi, .Alpha, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Omega],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Delta, .Iota, .Alpha, .Kappa, .Omicron, .Sigma, .Iota, .Alpha, .Iota],
    [.Epsilon, .Beta, .Delta, .Omicron, .Mu, .Eta, .Kappa, .Omicron, .Nu, .Tau, .Alpha],
    [.Epsilon, .Xi]
  ]
theorem v2_164_pair : verseCount .Greek v2_164 = 50 ∧ verseTotal .Greek v2_164 = 5192 := ⟨rfl, rfl⟩

/-- Acts 27:38 (Pym 70, 6411). -/
def v2_165 : VerseOf .Greek := [
    [.Kappa, .Omicron, .Rho, .Epsilon, .Sigma, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Omicron, .Phi, .Eta, .SigmaFinal],
    [.Epsilon, .Kappa, .Omicron, .Upsilon, .Phi, .Iota, .Zeta, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Beta, .Alpha, .Lambda, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Sigma, .Iota, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu]
  ]
theorem v2_165_pair : verseCount .Greek v2_165 = 70 ∧ verseTotal .Greek v2_165 = 6411 := ⟨rfl, rfl⟩

/-- Acts 27:39 (Pym 112, 10428). -/
def v2_166 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Iota, .Nu, .Omega, .Sigma, .Kappa, .Omicron, .Nu],
    [.Kappa, .Omicron, .Lambda, .Pi, .Omicron, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Iota, .Nu, .Alpha],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Nu, .Omicron, .Omicron, .Upsilon, .Nu],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Alpha],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Nu],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota],
    [.Delta, .Upsilon, .Nu, .Alpha, .Iota, .Nu, .Tau, .Omicron],
    [.Epsilon, .Xi, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Nu]
  ]
theorem v2_166_pair : verseCount .Greek v2_166 = 112 ∧ verseTotal .Greek v2_166 = 10428 := ⟨rfl, rfl⟩

/-- Acts 27:40 (Pym 130, 13857). -/
def v2_167 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Gamma, .Kappa, .Upsilon, .Rho, .Alpha, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Omega, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Alpha, .Nu],
    [.Alpha, .Mu, .Alpha],
    [.Alpha, .Nu, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Zeta, .Epsilon, .Upsilon, .Kappa, .Tau, .Eta, .Rho, .Iota, .Alpha, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Pi, .Eta, .Delta, .Alpha, .Lambda, .Iota, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Alpha, .Rho, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Rho, .Tau, .Epsilon, .Mu, .Omega, .Nu, .Alpha],
    [.Tau, .Eta],
    [.Pi, .Nu, .Epsilon, .Omicron, .Upsilon, .Sigma, .Eta],
    [.Kappa, .Alpha, .Tau, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Alpha, .Iota, .Gamma, .Iota, .Alpha, .Lambda, .Omicron, .Nu]
  ]
theorem v2_167_pair : verseCount .Greek v2_167 = 130 ∧ verseTotal .Greek v2_167 = 13857 := ⟨rfl, rfl⟩

/-- Acts 27:41 (Pym 109, 9417). -/
def v2_168 : VerseOf .Greek := [
    [.Pi, .Epsilon, .Rho, .Iota, .Pi, .Epsilon, .Sigma, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Delta, .Iota, .Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Kappa, .Epsilon, .Iota, .Lambda, .Alpha, .Nu],
    [.Tau, .Eta, .Nu],
    [.Nu, .Alpha, .Upsilon, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Eta],
    [.Mu, .Epsilon, .Nu],
    [.Pi, .Rho, .Omega, .Rho, .Alpha],
    [.Epsilon, .Rho, .Epsilon, .Iota, .Sigma, .Alpha, .Sigma, .Alpha],
    [.Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Alpha, .Sigma, .Alpha, .Lambda, .Epsilon, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Eta],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Upsilon, .Mu, .Nu, .Alpha],
    [.Epsilon, .Lambda, .Upsilon, .Epsilon, .Tau, .Omicron],
    [.Upsilon, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Beta, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_168_pair : verseCount .Greek v2_168 = 109 ∧ verseTotal .Greek v2_168 = 9417 := ⟨rfl, rfl⟩

/-- Acts 27:42 (Pym 78, 11625). -/
def v2_169 : VerseOf .Greek := [
    [.Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Omega, .Nu],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Iota, .Nu, .Alpha],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon, .Sigma, .Mu, .Omega, .Tau, .Alpha, .SigmaFinal],
    [.Alpha, .Pi, .Omicron, .Kappa, .Tau, .Epsilon, .Iota, .Nu, .Omega, .Sigma, .Iota, .Nu],
    [.Mu, .Eta],
    [.Tau, .Iota, .SigmaFinal],
    [.Epsilon, .Kappa, .Kappa, .Omicron, .Lambda, .Upsilon, .Mu, .Beta, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Phi, .Upsilon, .Gamma, .Eta]
  ]
theorem v2_169_pair : verseCount .Greek v2_169 = 78 ∧ verseTotal .Greek v2_169 = 11625 := ⟨rfl, rfl⟩

/-- Acts 27:43 (Pym 136, 17666). -/
def v2_170 : VerseOf .Greek := [
    [.Omicron],
    [.Delta, .Epsilon],
    [.Epsilon, .Kappa, .Alpha, .Tau, .Omicron, .Nu, .Tau, .Alpha, .Rho, .Chi, .Eta, .SigmaFinal],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Sigma, .Alpha, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Omega, .Lambda, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Beta, .Omicron, .Upsilon, .Lambda, .Eta, .Mu, .Alpha, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Kappa, .Epsilon, .Lambda, .Epsilon, .Upsilon, .Sigma, .Epsilon, .Nu],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Upsilon, .Nu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Kappa, .Omicron, .Lambda, .Upsilon, .Mu, .Beta, .Alpha, .Nu],
    [.Alpha, .Pi, .Omicron, .Rho, .Iota, .Psi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omega, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu],
    [.Epsilon, .Xi, .Iota, .Epsilon, .Nu, .Alpha, .Iota]
  ]
theorem v2_170_pair : verseCount .Greek v2_170 = 136 ∧ verseTotal .Greek v2_170 = 17666 := ⟨rfl, rfl⟩

/-- Acts 27:44 (Pym 98, 12435). -/
def v2_171 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Upsilon, .SigmaFinal],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Sigma, .Alpha, .Nu, .Iota, .Sigma, .Iota, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Iota, .Nu, .Omega, .Nu],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Lambda, .Omicron, .Iota, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Theta, .Eta, .Nu, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Gamma, .Eta, .Nu]
  ]
theorem v2_171_pair : verseCount .Greek v2_171 = 98 ∧ verseTotal .Greek v2_171 = 12435 := ⟨rfl, rfl⟩

/-- Acts 28:1 (Pym 50, 5014). -/
def v2_172 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Omicron, .Tau, .Epsilon],
    [.Epsilon, .Pi, .Epsilon, .Gamma, .Nu, .Omega, .Mu, .Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Mu, .Epsilon, .Lambda, .Iota, .Tau, .Eta],
    [.Eta],
    [.Nu, .Eta, .Sigma, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Lambda, .Epsilon, .Iota, .Tau, .Alpha, .Iota]
  ]
theorem v2_172_pair : verseCount .Greek v2_172 = 50 ∧ verseTotal .Greek v2_172 = 5014 := ⟨rfl, rfl⟩

/-- Acts 28:2 (Pym 121, 16213). -/
def v2_173 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Tau, .Epsilon],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .Iota],
    [.Pi, .Alpha, .Rho, .Epsilon, .Iota, .Chi, .Omicron, .Nu],
    [.Omicron, .Upsilon],
    [.Tau, .Eta, .Nu],
    [.Tau, .Upsilon, .Chi, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu],
    [.Phi, .Iota, .Lambda, .Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Psi, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Gamma, .Alpha, .Rho],
    [.Pi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Lambda, .Alpha, .Beta, .Omicron, .Nu, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron, .Nu],
    [.Upsilon, .Epsilon, .Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Nu],
    [.Epsilon, .Phi, .Epsilon, .Sigma, .Tau, .Omega, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Psi, .Upsilon, .Chi, .Omicron, .SigmaFinal]
  ]
theorem v2_173_pair : verseCount .Greek v2_173 = 121 ∧ verseTotal .Greek v2_173 = 16213 := ⟨rfl, rfl⟩

/-- Acts 28:3 (Pym 109, 14619). -/
def v2_174 : VerseOf .Greek := [
    [.Sigma, .Upsilon, .Sigma, .Tau, .Rho, .Epsilon, .Psi, .Alpha, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Phi, .Rho, .Upsilon, .Gamma, .Alpha, .Nu, .Omega, .Nu],
    [.Tau, .Iota],
    [.Pi, .Lambda, .Eta, .Theta, .Omicron, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota],
    [.Tau, .Eta, .Nu],
    [.Pi, .Upsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Chi, .Iota, .Delta, .Nu, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Epsilon, .Rho, .Mu, .Eta, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Lambda, .Theta, .Omicron, .Upsilon, .Sigma, .Alpha],
    [.Kappa, .Alpha, .Theta, .Eta, .Psi, .Epsilon],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon]
  ]
theorem v2_174_pair : verseCount .Greek v2_174 = 109 ∧ verseTotal .Greek v2_174 = 14619 := ⟨rfl, rfl⟩

/-- Acts 28:4 (Pym 144, 15782). -/
def v2_175 : VerseOf .Greek := [
    [.Omega, .SigmaFinal],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Delta, .Omicron, .Nu],
    [.Omicron, .Iota],
    [.Beta, .Alpha, .Rho, .Beta, .Alpha, .Rho, .Omicron, .Iota],
    [.Kappa, .Rho, .Epsilon, .Mu, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Pi, .Alpha, .Nu, .Tau, .Omega, .SigmaFinal],
    [.Phi, .Omicron, .Nu, .Epsilon, .Upsilon, .SigmaFinal],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron],
    [.Alpha, .Nu, .Theta, .Rho, .Omega, .Pi, .Omicron, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Delta, .Iota, .Alpha, .Sigma, .Omega, .Theta, .Epsilon, .Nu, .Tau, .Alpha],
    [.Epsilon, .Kappa],
    [.Tau, .Eta, .SigmaFinal],
    [.Theta, .Alpha, .Lambda, .Alpha, .Sigma, .Sigma, .Eta, .SigmaFinal],
    [.Eta],
    [.Delta, .Iota, .Kappa, .Eta],
    [.Zeta, .Eta, .Nu],
    [.Omicron, .Upsilon, .Kappa],
    [.Epsilon, .Iota, .Alpha, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_175_pair : verseCount .Greek v2_175 = 144 ∧ verseTotal .Greek v2_175 = 15782 := ⟨rfl, rfl⟩

/-- Acts 28:5 (Pym 49, 4080). -/
def v2_176 : VerseOf .Greek := [
    [.Omicron],
    [.Mu, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Alpha, .Pi, .Omicron, .Tau, .Iota, .Nu, .Alpha, .Xi, .Alpha, .SigmaFinal],
    [.Tau, .Omicron],
    [.Theta, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Upsilon, .Rho],
    [.Epsilon, .Pi, .Alpha, .Theta, .Epsilon, .Nu],
    [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu],
    [.Kappa, .Alpha, .Kappa, .Omicron, .Nu]
  ]
theorem v2_176_pair : verseCount .Greek v2_176 = 49 ∧ verseTotal .Greek v2_176 = 4080 := ⟨rfl, rfl⟩

/-- Acts 28:6 (Pym 158, 16795). -/
def v2_177 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Delta, .Omicron, .Kappa, .Omega, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Mu, .Epsilon, .Lambda, .Lambda, .Epsilon, .Iota, .Nu],
    [.Pi, .Iota, .Mu, .Pi, .Rho, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Eta],
    [.Kappa, .Alpha, .Tau, .Alpha, .Pi, .Iota, .Pi, .Tau, .Epsilon, .Iota, .Nu],
    [.Alpha, .Phi, .Nu, .Omega],
    [.Nu, .Epsilon, .Kappa, .Rho, .Omicron, .Nu],
    [.Epsilon, .Pi, .Iota],
    [.Pi, .Omicron, .Lambda, .Upsilon],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Sigma, .Delta, .Omicron, .Kappa, .Omega, .Nu, .Tau, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omega, .Rho, .Omicron, .Upsilon, .Nu, .Tau, .Omega, .Nu],
    [.Mu, .Eta, .Delta, .Epsilon, .Nu],
    [.Alpha, .Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Gamma, .Iota, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Mu, .Epsilon, .Tau, .Alpha, .Beta, .Alpha, .Lambda, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Epsilon, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Theta, .Epsilon, .Omicron, .Nu]
  ]
theorem v2_177_pair : verseCount .Greek v2_177 = 158 ∧ verseTotal .Greek v2_177 = 16795 := ⟨rfl, rfl⟩

/-- Acts 28:7 (Pym 114, 15510). -/
def v2_178 : VerseOf .Greek := [
    [.Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Nu],
    [.Tau, .Omicron, .Pi, .Omicron, .Nu],
    [.Epsilon, .Kappa, .Epsilon, .Iota, .Nu, .Omicron, .Nu],
    [.Upsilon, .Pi, .Eta, .Rho, .Chi, .Epsilon, .Nu],
    [.Chi, .Omega, .Rho, .Iota, .Alpha],
    [.Tau, .Omega],
    [.Pi, .Rho, .Omega, .Tau, .Omega],
    [.Tau, .Eta, .SigmaFinal],
    [.Nu, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Omicron, .Nu, .Omicron, .Mu, .Alpha, .Tau, .Iota],
    [.Pi, .Omicron, .Pi, .Lambda, .Iota, .Omega],
    [.Omicron, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Phi, .Iota, .Lambda, .Omicron, .Phi, .Rho, .Omicron, .Nu, .Omega, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Nu, .Iota, .Sigma, .Epsilon, .Nu]
  ]
theorem v2_178_pair : verseCount .Greek v2_178 = 114 ∧ verseTotal .Greek v2_178 = 15510 := ⟨rfl, rfl⟩

/-- Acts 28:8 (Pym 139, 16533). -/
def v2_179 : VerseOf .Greek := [
    [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron],
    [.Delta, .Epsilon],
    [.Tau, .Omicron, .Nu],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Pi, .Lambda, .Iota, .Omicron, .Upsilon],
    [.Pi, .Upsilon, .Rho, .Epsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Upsilon, .Sigma, .Epsilon, .Nu, .Tau, .Epsilon, .Rho, .Iota, .Omega],
    [.Sigma, .Upsilon, .Nu, .Epsilon, .Chi, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Nu],
    [.Kappa, .Alpha, .Tau, .Alpha, .Kappa, .Epsilon, .Iota, .Sigma, .Theta, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Omicron, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Epsilon, .Lambda, .Theta, .Omega, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Epsilon, .Upsilon, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Theta, .Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Iota, .Alpha, .Sigma, .Alpha, .Tau, .Omicron],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_179_pair : verseCount .Greek v2_179 = 139 ∧ verseTotal .Greek v2_179 = 16533 := ⟨rfl, rfl⟩

/-- Acts 28:9 (Pym 80, 8609). -/
def v2_180 : VerseOf .Greek := [
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon],
    [.Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Lambda, .Omicron, .Iota, .Pi, .Omicron, .Iota],
    [.Omicron, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Eta, .Sigma, .Omega],
    [.Epsilon, .Chi, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Sigma, .Theta, .Epsilon, .Nu, .Epsilon, .Iota, .Alpha, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .Sigma, .Eta, .Rho, .Chi, .Omicron, .Nu, .Tau, .Omicron],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Theta, .Epsilon, .Rho, .Alpha, .Pi, .Epsilon, .Upsilon, .Omicron, .Nu, .Tau, .Omicron]
  ]
theorem v2_180_pair : verseCount .Greek v2_180 = 80 ∧ verseTotal .Greek v2_180 = 8609 := ⟨rfl, rfl⟩

/-- Acts 28:10 (Pym 67, 5179). -/
def v2_181 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Omicron, .Lambda, .Lambda, .Alpha, .Iota, .SigmaFinal],
    [.Tau, .Iota, .Mu, .Alpha, .Iota, .SigmaFinal],
    [.Epsilon, .Tau, .Iota, .Mu, .Eta, .Sigma, .Alpha, .Nu],
    [.Eta, .Mu, .Alpha, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Nu, .Alpha, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Theta, .Epsilon, .Nu, .Tau, .Omicron],
    [.Tau, .Alpha],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Alpha, .SigmaFinal],
    [.Chi, .Rho, .Epsilon, .Iota, .Alpha, .SigmaFinal]
  ]
theorem v2_181_pair : verseCount .Greek v2_181 = 67 ∧ verseTotal .Greek v2_181 = 5179 := ⟨rfl, rfl⟩

/-- Acts 28:11 (Pym 85, 9264). -/
def v2_182 : VerseOf .Greek := [
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Delta, .Epsilon],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal],
    [.Mu, .Eta, .Nu, .Alpha, .SigmaFinal],
    [.Alpha, .Nu, .Eta, .Chi, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Nu],
    [.Pi, .Lambda, .Omicron, .Iota, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Kappa, .Epsilon, .Chi, .Epsilon, .Iota, .Mu, .Alpha, .Kappa, .Omicron, .Tau, .Iota],
    [.Epsilon, .Nu],
    [.Tau, .Eta],
    [.Nu, .Eta, .Sigma, .Omega],
    [.Alpha, .Lambda, .Epsilon, .Xi, .Alpha, .Nu, .Delta, .Rho, .Iota, .Nu, .Omega],
    [.Pi, .Alpha, .Rho, .Alpha, .Sigma, .Eta, .Mu, .Omega],
    [.Delta, .Iota, .Omicron, .Sigma, .Kappa, .Omicron, .Upsilon, .Rho, .Omicron, .Iota, .SigmaFinal]
  ]
theorem v2_182_pair : verseCount .Greek v2_182 = 85 ∧ verseTotal .Greek v2_182 = 9264 := ⟨rfl, rfl⟩

/-- Acts 28:12 (Pym 49, 4589). -/
def v2_183 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Kappa, .Alpha, .Tau, .Alpha, .Chi, .Theta, .Epsilon, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Sigma, .Upsilon, .Rho, .Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Mu, .Epsilon, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal]
  ]
theorem v2_183_pair : verseCount .Greek v2_183 = 49 ∧ verseTotal .Greek v2_183 = 4589 := ⟨rfl, rfl⟩

/-- Acts 28:13 (Pym 99, 7350). -/
def v2_184 : VerseOf .Greek := [
    [.Omicron, .Theta, .Epsilon, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Epsilon, .Lambda, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Kappa, .Alpha, .Tau, .Eta, .Nu, .Tau, .Eta, .Sigma, .Alpha, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Rho, .Eta, .Gamma, .Iota, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Mu, .Iota, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Epsilon, .Pi, .Iota, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Tau, .Omicron, .Upsilon],
    [.Delta, .Epsilon, .Upsilon, .Tau, .Epsilon, .Rho, .Alpha, .Iota, .Omicron, .Iota],
    [.Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Omicron, .Tau, .Iota, .Omicron, .Lambda, .Omicron, .Upsilon, .SigmaFinal]
  ]
theorem v2_184_pair : verseCount .Greek v2_184 = 99 ∧ verseTotal .Greek v2_184 = 7350 := ⟨rfl, rfl⟩

/-- Acts 28:14 (Pym 84, 8794). -/
def v2_185 : VerseOf .Greek := [
    [.Omicron, .Upsilon],
    [.Epsilon, .Upsilon, .Rho, .Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Lambda, .Eta, .Theta, .Eta, .Mu, .Epsilon, .Nu],
    [.Pi, .Alpha, .Rho],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Pi, .Iota, .Mu, .Epsilon, .Iota, .Nu, .Alpha, .Iota],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Epsilon, .Pi, .Tau, .Alpha],
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Upsilon, .Tau, .Omega, .SigmaFinal],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Rho, .Omega, .Mu, .Eta, .Nu],
    [.Eta, .Lambda, .Theta, .Alpha, .Mu, .Epsilon, .Nu]
  ]
theorem v2_185_pair : verseCount .Greek v2_185 = 84 ∧ verseTotal .Greek v2_185 = 8794 := ⟨rfl, rfl⟩

/-- Acts 28:15 (Pym 131, 16620). -/
def v2_186 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Kappa, .Epsilon, .Iota, .Theta, .Epsilon, .Nu],
    [.Omicron, .Iota],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Eta, .Mu, .Omega, .Nu],
    [.Eta, .Lambda, .Theta, .Alpha, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Alpha, .Pi, .Alpha, .Nu, .Tau, .Eta, .Sigma, .Iota, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Alpha, .Chi, .Rho, .Iota],
    [.Alpha, .Pi, .Pi, .Iota, .Omicron, .Upsilon],
    [.Phi, .Omicron, .Rho, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Rho, .Iota, .Omega, .Nu],
    [.Tau, .Alpha, .Beta, .Epsilon, .Rho, .Nu, .Omega, .Nu],
    [.Omicron, .Upsilon, .SigmaFinal],
    [.Iota, .Delta, .Omega, .Nu],
    [.Omicron],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .SigmaFinal],
    [.Epsilon, .Upsilon, .Chi, .Alpha, .Rho, .Iota, .Sigma, .Tau, .Eta, .Sigma, .Alpha, .SigmaFinal],
    [.Tau, .Omega],
    [.Theta, .Epsilon, .Omega],
    [.Epsilon, .Lambda, .Alpha, .Beta, .Epsilon],
    [.Theta, .Alpha, .Rho, .Sigma, .Omicron, .SigmaFinal]
  ]
theorem v2_186_pair : verseCount .Greek v2_186 = 131 ∧ verseTotal .Greek v2_186 = 16620 := ⟨rfl, rfl⟩

/-- Acts 28:16 (Pym 82, 12381). -/
def v2_187 : VerseOf .Greek := [
    [.Omicron, .Tau, .Epsilon],
    [.Delta, .Epsilon],
    [.Epsilon, .Iota, .Sigma, .Eta, .Lambda, .Theta, .Omicron, .Mu, .Epsilon, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Rho, .Omega, .Mu, .Eta, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Tau, .Rho, .Alpha, .Pi, .Eta],
    [.Tau, .Omega],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omega],
    [.Mu, .Epsilon, .Nu, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Theta],
    [.Epsilon, .Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Upsilon, .Nu],
    [.Tau, .Omega],
    [.Phi, .Upsilon, .Lambda, .Alpha, .Sigma, .Sigma, .Omicron, .Nu, .Tau, .Iota],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Sigma, .Tau, .Rho, .Alpha, .Tau, .Iota, .Omega, .Tau, .Eta]
  ]
theorem v2_187_pair : verseCount .Greek v2_187 = 82 ∧ verseTotal .Greek v2_187 = 12381 := ⟨rfl, rfl⟩

/-- Acts 28:17 (Pym 217, 30732) — word-decomposed (long verse). -/
def v2_188_w0 : WordOf .Greek := [.Epsilon, .Gamma, .Epsilon, .Nu, .Epsilon, .Tau, .Omicron]
def v2_188_w1 : WordOf .Greek := [.Delta, .Epsilon]
def v2_188_w2 : WordOf .Greek := [.Mu, .Epsilon, .Tau, .Alpha]
def v2_188_w3 : WordOf .Greek := [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .SigmaFinal]
def v2_188_w4 : WordOf .Greek := [.Tau, .Rho, .Epsilon, .Iota, .SigmaFinal]
def v2_188_w5 : WordOf .Greek := [.Sigma, .Upsilon, .Gamma, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota]
def v2_188_w6 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
def v2_188_w7 : WordOf .Greek := [.Tau, .Omicron, .Upsilon, .SigmaFinal]
def v2_188_w8 : WordOf .Greek := [.Omicron, .Nu, .Tau, .Alpha, .SigmaFinal]
def v2_188_w9 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v2_188_w10 : WordOf .Greek := [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu]
def v2_188_w11 : WordOf .Greek := [.Pi, .Rho, .Omega, .Tau, .Omicron, .Upsilon, .SigmaFinal]
def v2_188_w12 : WordOf .Greek := [.Sigma, .Upsilon, .Nu, .Epsilon, .Lambda, .Theta, .Omicron, .Nu, .Tau, .Omega, .Nu]
def v2_188_w13 : WordOf .Greek := [.Delta, .Epsilon]
def v2_188_w14 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omega, .Nu]
def v2_188_w15 : WordOf .Greek := [.Epsilon, .Lambda, .Epsilon, .Gamma, .Epsilon, .Nu]
def v2_188_w16 : WordOf .Greek := [.Pi, .Rho, .Omicron, .SigmaFinal]
def v2_188_w17 : WordOf .Greek := [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal]
def v2_188_w18 : WordOf .Greek := [.Epsilon, .Gamma, .Omega]
def v2_188_w19 : WordOf .Greek := [.Alpha, .Nu, .Delta, .Rho, .Epsilon, .SigmaFinal]
def v2_188_w20 : WordOf .Greek := [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omicron, .Iota]
def v2_188_w21 : WordOf .Greek := [.Omicron, .Upsilon, .Delta, .Epsilon, .Nu]
def v2_188_w22 : WordOf .Greek := [.Epsilon, .Nu, .Alpha, .Nu, .Tau, .Iota, .Omicron, .Nu]
def v2_188_w23 : WordOf .Greek := [.Pi, .Omicron, .Iota, .Eta, .Sigma, .Alpha, .SigmaFinal]
def v2_188_w24 : WordOf .Greek := [.Tau, .Omega]
def v2_188_w25 : WordOf .Greek := [.Lambda, .Alpha, .Omega]
def v2_188_w26 : WordOf .Greek := [.Eta]
def v2_188_w27 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v2_188_w28 : WordOf .Greek := [.Epsilon, .Theta, .Epsilon, .Sigma, .Iota]
def v2_188_w29 : WordOf .Greek := [.Tau, .Omicron, .Iota, .SigmaFinal]
def v2_188_w30 : WordOf .Greek := [.Pi, .Alpha, .Tau, .Rho, .Omega, .Omicron, .Iota, .SigmaFinal]
def v2_188_w31 : WordOf .Greek := [.Delta, .Epsilon, .Sigma, .Mu, .Iota, .Omicron, .SigmaFinal]
def v2_188_w32 : WordOf .Greek := [.Epsilon, .Xi]
def v2_188_w33 : WordOf .Greek := [.Iota, .Epsilon, .Rho, .Omicron, .Sigma, .Omicron, .Lambda, .Upsilon, .Mu, .Omega, .Nu]
def v2_188_w34 : WordOf .Greek := [.Pi, .Alpha, .Rho, .Epsilon, .Delta, .Omicron, .Theta, .Eta, .Nu]
def v2_188_w35 : WordOf .Greek := [.Epsilon, .Iota, .SigmaFinal]
def v2_188_w36 : WordOf .Greek := [.Tau, .Alpha, .SigmaFinal]
def v2_188_w37 : WordOf .Greek := [.Chi, .Epsilon, .Iota, .Rho, .Alpha, .SigmaFinal]
def v2_188_w38 : WordOf .Greek := [.Tau, .Omega, .Nu]
def v2_188_w39 : WordOf .Greek := [.Rho, .Omega, .Mu, .Alpha, .Iota, .Omega, .Nu]
def v2_188 : VerseOf .Greek := [v2_188_w0, v2_188_w1, v2_188_w2, v2_188_w3, v2_188_w4, v2_188_w5, v2_188_w6, v2_188_w7, v2_188_w8, v2_188_w9, v2_188_w10, v2_188_w11, v2_188_w12, v2_188_w13, v2_188_w14, v2_188_w15, v2_188_w16, v2_188_w17, v2_188_w18, v2_188_w19, v2_188_w20, v2_188_w21, v2_188_w22, v2_188_w23, v2_188_w24, v2_188_w25, v2_188_w26, v2_188_w27, v2_188_w28, v2_188_w29, v2_188_w30, v2_188_w31, v2_188_w32, v2_188_w33, v2_188_w34, v2_188_w35, v2_188_w36, v2_188_w37, v2_188_w38, v2_188_w39]
theorem v2_188_pair : verseCount .Greek v2_188 = 217 ∧ verseTotal .Greek v2_188 = 30732 := ⟨rfl, rfl⟩

/-- Acts 28:18 (Pym 78, 6439). -/
def v2_189 : VerseOf .Greek := [
    [.Omicron, .Iota, .Tau, .Iota, .Nu, .Epsilon, .SigmaFinal],
    [.Alpha, .Nu, .Alpha, .Kappa, .Rho, .Iota, .Nu, .Alpha, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Mu, .Epsilon],
    [.Epsilon, .Beta, .Omicron, .Upsilon, .Lambda, .Omicron, .Nu, .Tau, .Omicron],
    [.Alpha, .Pi, .Omicron, .Lambda, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Delta, .Iota, .Alpha],
    [.Tau, .Omicron],
    [.Mu, .Eta, .Delta, .Epsilon, .Mu, .Iota, .Alpha, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Theta, .Alpha, .Nu, .Alpha, .Tau, .Omicron, .Upsilon],
    [.Upsilon, .Pi, .Alpha, .Rho, .Chi, .Epsilon, .Iota, .Nu],
    [.Epsilon, .Nu],
    [.Epsilon, .Mu, .Omicron, .Iota]
  ]
theorem v2_189_pair : verseCount .Greek v2_189 = 78 ∧ verseTotal .Greek v2_189 = 6439 := ⟨rfl, rfl⟩

/-- Acts 28:19 (Pym 88, 11844). -/
def v2_190 : VerseOf .Greek := [
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Omicron, .Nu, .Tau, .Omega, .Nu],
    [.Delta, .Epsilon],
    [.Tau, .Omega, .Nu],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Omega, .Nu],
    [.Eta, .Nu, .Alpha, .Gamma, .Kappa, .Alpha, .Sigma, .Theta, .Eta, .Nu],
    [.Epsilon, .Pi, .Iota, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha, .Sigma, .Theta, .Alpha, .Iota],
    [.Kappa, .Alpha, .Iota, .Sigma, .Alpha, .Rho, .Alpha],
    [.Omicron, .Upsilon, .Chi],
    [.Omega, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Epsilon, .Theta, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Mu, .Omicron, .Upsilon],
    [.Epsilon, .Chi, .Omega, .Nu],
    [.Tau, .Iota],
    [.Kappa, .Alpha, .Tau, .Eta, .Gamma, .Omicron, .Rho, .Epsilon, .Iota, .Nu]
  ]
theorem v2_190_pair : verseCount .Greek v2_190 = 88 ∧ verseTotal .Greek v2_190 = 11844 := ⟨rfl, rfl⟩

/-- Acts 28:20 (Pym 107, 8902). -/
def v2_191 : VerseOf .Greek := [
    [.Delta, .Iota, .Alpha],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Iota, .Tau, .Iota, .Alpha, .Nu],
    [.Pi, .Alpha, .Rho, .Epsilon, .Kappa, .Alpha, .Lambda, .Epsilon, .Sigma, .Alpha],
    [.Upsilon, .Mu, .Alpha, .SigmaFinal],
    [.Iota, .Delta, .Epsilon, .Iota, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Pi, .Rho, .Omicron, .Sigma, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Alpha, .Iota],
    [.Epsilon, .Nu, .Epsilon, .Kappa, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Epsilon, .Lambda, .Pi, .Iota, .Delta, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Sigma, .Rho, .Alpha, .Eta, .Lambda],
    [.Tau, .Eta, .Nu],
    [.Alpha, .Lambda, .Upsilon, .Sigma, .Iota, .Nu],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .Nu],
    [.Pi, .Epsilon, .Rho, .Iota, .Kappa, .Epsilon, .Iota, .Mu, .Alpha, .Iota]
  ]
theorem v2_191_pair : verseCount .Greek v2_191 = 107 ∧ verseTotal .Greek v2_191 = 8902 := ⟨rfl, rfl⟩

/-- Acts 28:21 (Pym 130, 12015). -/
def v2_192 : VerseOf .Greek := [
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .Pi, .Alpha, .Nu],
    [.Eta, .Mu, .Epsilon, .Iota, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Gamma, .Rho, .Alpha, .Mu, .Mu, .Alpha, .Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Epsilon, .Delta, .Epsilon, .Xi, .Alpha, .Mu, .Epsilon, .Theta, .Alpha],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Eta, .SigmaFinal],
    [.Iota, .Omicron, .Upsilon, .Delta, .Alpha, .Iota, .Alpha, .SigmaFinal],
    [.Omicron, .Upsilon, .Tau, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha, .Gamma, .Epsilon, .Nu, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Iota, .SigmaFinal],
    [.Tau, .Omega, .Nu],
    [.Alpha, .Delta, .Epsilon, .Lambda, .Phi, .Omega, .Nu],
    [.Alpha, .Pi, .Eta, .Gamma, .Gamma, .Epsilon, .Iota, .Lambda, .Epsilon, .Nu],
    [.Eta],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Tau, .Iota],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Sigma, .Omicron, .Upsilon],
    [.Pi, .Omicron, .Nu, .Eta, .Rho, .Omicron, .Nu]
  ]
theorem v2_192_pair : verseCount .Greek v2_192 = 130 ∧ verseTotal .Greek v2_192 = 12015 := ⟨rfl, rfl⟩

/-- Acts 28:22 (Pym 97, 11310). -/
def v2_193 : VerseOf .Greek := [
    [.Alpha, .Xi, .Iota, .Omicron, .Upsilon, .Mu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Pi, .Alpha, .Rho, .Alpha],
    [.Sigma, .Omicron, .Upsilon],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Alpha, .Iota],
    [.Alpha],
    [.Phi, .Rho, .Omicron, .Nu, .Epsilon, .Iota, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Gamma, .Alpha, .Rho],
    [.Tau, .Eta, .SigmaFinal],
    [.Alpha, .Iota, .Rho, .Epsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Tau, .Alpha, .Upsilon, .Tau, .Eta, .SigmaFinal],
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Eta, .Mu, .Iota, .Nu],
    [.Epsilon, .Sigma, .Tau, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .Chi, .Omicron, .Upsilon],
    [.Alpha, .Nu, .Tau, .Iota, .Lambda, .Epsilon, .Gamma, .Epsilon, .Tau, .Alpha, .Iota]
  ]
theorem v2_193_pair : verseCount .Greek v2_193 = 97 ∧ verseTotal .Greek v2_193 = 11310 := ⟨rfl, rfl⟩

/-- Acts 28:23 (Pym 177, 23635). -/
def v2_194 : VerseOf .Greek := [
    [.Tau, .Alpha, .Xi, .Alpha, .Mu, .Epsilon, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omega],
    [.Eta, .Mu, .Epsilon, .Rho, .Alpha, .Nu],
    [.Eta, .Kappa, .Omicron, .Nu],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu],
    [.Epsilon, .Iota, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Xi, .Epsilon, .Nu, .Iota, .Alpha, .Nu],
    [.Pi, .Lambda, .Epsilon, .Iota, .Omicron, .Nu, .Epsilon, .SigmaFinal],
    [.Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Xi, .Epsilon, .Tau, .Iota, .Theta, .Epsilon, .Tau, .Omicron],
    [.Delta, .Iota, .Alpha, .Mu, .Alpha, .Rho, .Tau, .Upsilon, .Rho, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .SigmaFinal],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Pi, .Epsilon, .Iota, .Theta, .Omega, .Nu],
    [.Tau, .Epsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Alpha, .Pi, .Omicron],
    [.Tau, .Epsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Nu, .Omicron, .Mu, .Omicron, .Upsilon],
    [.Mu, .Omega, .Upsilon, .Sigma, .Epsilon, .Omega, .SigmaFinal],
    [.Kappa, .Alpha, .Iota],
    [.Tau, .Omega, .Nu],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omega, .Nu],
    [.Alpha, .Pi, .Omicron],
    [.Pi, .Rho, .Omega, .Iota],
    [.Epsilon, .Omega, .SigmaFinal],
    [.Epsilon, .Sigma, .Pi, .Epsilon, .Rho, .Alpha, .SigmaFinal]
  ]
theorem v2_194_pair : verseCount .Greek v2_194 = 177 ∧ verseTotal .Greek v2_194 = 23635 := ⟨rfl, rfl⟩

/-- Acts 28:24 (Pym 43, 3075). -/
def v2_195 : VerseOf .Greek := [
    [.Kappa, .Alpha, .Iota],
    [.Omicron, .Iota],
    [.Mu, .Epsilon, .Nu],
    [.Epsilon, .Pi, .Epsilon, .Iota, .Theta, .Omicron, .Nu, .Tau, .Omicron],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Lambda, .Epsilon, .Gamma, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Iota, .SigmaFinal],
    [.Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Eta, .Pi, .Iota, .Sigma, .Tau, .Omicron, .Upsilon, .Nu]
  ]
theorem v2_195_pair : verseCount .Greek v2_195 = 43 ∧ verseTotal .Greek v2_195 = 3075 := ⟨rfl, rfl⟩

/-- Acts 28:25 (Pym 130, 17279). -/
def v2_196 : VerseOf .Greek := [
    [.Alpha, .Sigma, .Upsilon, .Mu, .Phi, .Omega, .Nu, .Omicron, .Iota],
    [.Delta, .Epsilon],
    [.Omicron, .Nu, .Tau, .Epsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Lambda, .Lambda, .Eta, .Lambda, .Omicron, .Upsilon, .SigmaFinal],
    [.Alpha, .Pi, .Epsilon, .Lambda, .Upsilon, .Omicron, .Nu, .Tau, .Omicron],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu, .Tau, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Alpha, .Upsilon, .Lambda, .Omicron, .Upsilon],
    [.Rho, .Eta, .Mu, .Alpha],
    [.Epsilon, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Kappa, .Alpha, .Lambda, .Omega, .SigmaFinal],
    [.Tau, .Omicron],
    [.Pi, .Nu, .Epsilon, .Upsilon, .Mu, .Alpha],
    [.Tau, .Omicron],
    [.Alpha, .Gamma, .Iota, .Omicron, .Nu],
    [.Epsilon, .Lambda, .Alpha, .Lambda, .Eta, .Sigma, .Epsilon, .Nu],
    [.Delta, .Iota, .Alpha],
    [.Eta, .Sigma, .Alpha, .Iota, .Omicron, .Upsilon],
    [.Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .Phi, .Eta, .Tau, .Omicron, .Upsilon],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Alpha, .Tau, .Epsilon, .Rho, .Alpha, .SigmaFinal],
    [.Upsilon, .Mu, .Omega, .Nu]
  ]
theorem v2_196_pair : verseCount .Greek v2_196 = 130 ∧ verseTotal .Greek v2_196 = 17279 := ⟨rfl, rfl⟩

/-- Acts 28:26 (Pym 95, 9635). -/
def v2_197 : VerseOf .Greek := [
    [.Lambda, .Epsilon, .Gamma, .Omega, .Nu],
    [.Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Theta, .Eta, .Tau, .Iota],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Tau, .Omicron, .Nu],
    [.Lambda, .Alpha, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron, .Nu],
    [.Kappa, .Alpha, .Iota],
    [.Epsilon, .Iota, .Pi, .Omicron, .Nu],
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
theorem v2_197_pair : verseCount .Greek v2_197 = 95 ∧ verseTotal .Greek v2_197 = 9635 := ⟨rfl, rfl⟩

/-- Acts 28:27 (Pym 179, 25288). -/
def v2_198 : VerseOf .Greek := [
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
theorem v2_198_pair : verseCount .Greek v2_198 = 179 ∧ verseTotal .Greek v2_198 = 25288 := ⟨rfl, rfl⟩

/-- Acts 28:28 (Pym 80, 11948). -/
def v2_199 : VerseOf .Greek := [
    [.Gamma, .Nu, .Omega, .Sigma, .Tau, .Omicron, .Nu],
    [.Omicron, .Upsilon, .Nu],
    [.Epsilon, .Sigma, .Tau, .Omega],
    [.Upsilon, .Mu, .Iota, .Nu],
    [.Omicron, .Tau, .Iota],
    [.Tau, .Omicron, .Iota, .SigmaFinal],
    [.Epsilon, .Theta, .Nu, .Epsilon, .Sigma, .Iota, .Nu],
    [.Alpha, .Pi, .Epsilon, .Sigma, .Tau, .Alpha, .Lambda, .Eta],
    [.Tau, .Omicron, .Upsilon, .Tau, .Omicron],
    [.Tau, .Omicron],
    [.Sigma, .Omega, .Tau, .Eta, .Rho, .Iota, .Omicron, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Kappa, .Omicron, .Upsilon, .Sigma, .Omicron, .Nu, .Tau, .Alpha, .Iota]
  ]
theorem v2_199_pair : verseCount .Greek v2_199 = 80 ∧ verseTotal .Greek v2_199 = 11948 := ⟨rfl, rfl⟩

/-- Acts 28:30 (Pym 83, 8735). -/
def v2_200 : VerseOf .Greek := [
    [.Epsilon, .Nu, .Epsilon, .Mu, .Epsilon, .Iota, .Nu, .Epsilon, .Nu],
    [.Delta, .Epsilon],
    [.Delta, .Iota, .Epsilon, .Tau, .Iota, .Alpha, .Nu],
    [.Omicron, .Lambda, .Eta, .Nu],
    [.Epsilon, .Nu],
    [.Iota, .Delta, .Iota, .Omega],
    [.Mu, .Iota, .Sigma, .Theta, .Omega, .Mu, .Alpha, .Tau, .Iota],
    [.Kappa, .Alpha, .Iota],
    [.Alpha, .Pi, .Epsilon, .Delta, .Epsilon, .Chi, .Epsilon, .Tau, .Omicron],
    [.Pi, .Alpha, .Nu, .Tau, .Alpha, .SigmaFinal],
    [.Tau, .Omicron, .Upsilon, .SigmaFinal],
    [.Epsilon, .Iota, .Sigma, .Pi, .Omicron, .Rho, .Epsilon, .Upsilon, .Omicron, .Mu, .Epsilon, .Nu, .Omicron, .Upsilon, .SigmaFinal],
    [.Pi, .Rho, .Omicron, .SigmaFinal],
    [.Alpha, .Upsilon, .Tau, .Omicron, .Nu]
  ]
theorem v2_200_pair : verseCount .Greek v2_200 = 83 ∧ verseTotal .Greek v2_200 = 8735 := ⟨rfl, rfl⟩

/-- Acts 28:31 (Pym 91, 13539). -/
def v2_201 : VerseOf .Greek := [
    [.Kappa, .Eta, .Rho, .Upsilon, .Sigma, .Sigma, .Omega, .Nu],
    [.Tau, .Eta, .Nu],
    [.Beta, .Alpha, .Sigma, .Iota, .Lambda, .Epsilon, .Iota, .Alpha, .Nu],
    [.Tau, .Omicron, .Upsilon],
    [.Theta, .Epsilon, .Omicron, .Upsilon],
    [.Kappa, .Alpha, .Iota],
    [.Delta, .Iota, .Delta, .Alpha, .Sigma, .Kappa, .Omega, .Nu],
    [.Tau, .Alpha],
    [.Pi, .Epsilon, .Rho, .Iota],
    [.Tau, .Omicron, .Upsilon],
    [.Kappa, .Upsilon, .Rho, .Iota, .Omicron, .Upsilon],
    [.Iota, .Eta, .Sigma, .Omicron, .Upsilon],
    [.Chi, .Rho, .Iota, .Sigma, .Tau, .Omicron, .Upsilon],
    [.Mu, .Epsilon, .Tau, .Alpha],
    [.Pi, .Alpha, .Sigma, .Eta, .SigmaFinal],
    [.Pi, .Alpha, .Rho, .Rho, .Eta, .Sigma, .Iota, .Alpha, .SigmaFinal],
    [.Alpha, .Kappa, .Omega, .Lambda, .Upsilon, .Tau, .Omega, .SigmaFinal]
  ]
theorem v2_201_pair : verseCount .Greek v2_201 = 91 ∧ verseTotal .Greek v2_201 = 13539 := ⟨rfl, rfl⟩
